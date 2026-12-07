-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Moise308NestedShell.lean, DifferentialGeometry/Topology/PiecewiseLinear/Moise308Nested.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Piecewise
import Submission.DG.Topology.PiecewiseLinear.MoiseChain
import Submission.DG.Topology.Homotopy.ConvexProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Submission.DG.Topology.FundamentalGroup.Retraction
import Submission.DG.Topology.FundamentalGroup.Circle

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Moise308NestedShell.lean ======
section


open Set
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

private noncomputable abbrev ShellCircle := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
private abbrev ShellModel := (ShellCircle × ShellCircle) × Set.Icc (0 : ℝ) 1

private theorem frontier_eq_inter_closure_diff
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₁ : IsClosed S₁) (hsub : S₁ ⊆ interior S₂) :
    frontier S₁ = S₁ ∩ closure (S₂ \ S₁) := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [frontier_eq_closure_inter_closure] at hx
    have hxS₁ : x ∈ S₁ := hS₁.closure_eq ▸ hx.1
    refine ⟨hxS₁, ?_⟩
    rw [mem_closure_iff]
    intro U hU hxU
    have hxint : x ∈ interior S₂ := hsub hxS₁
    have hU' : IsOpen (U ∩ interior S₂) := hU.inter isOpen_interior
    have hxU' : x ∈ U ∩ interior S₂ := ⟨hxU, hxint⟩
    obtain ⟨y, hyU, hyc⟩ := mem_closure_iff.mp hx.2 (U ∩ interior S₂) hU' hxU'
    exact ⟨y, hyU.1, ⟨interior_subset hyU.2, hyc⟩⟩
  · intro x hx
    have hxS₁ : x ∈ S₁ := hx.1
    have hxX : x ∈ closure (S₂ \ S₁) := hx.2
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure hxS₁, ?_⟩
    exact closure_mono (by
      intro y hy
      exact hy.2) hxX

private theorem solidTorus_union_shell
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₂ : IsClosed S₂) (hsub : S₁ ⊆ interior S₂) :
    S₂ = S₁ ∪ closure (S₂ \ S₁) := by
  apply Set.Subset.antisymm
  · intro x hx
    by_cases h₁ : x ∈ S₁
    · exact Or.inl h₁
    · exact Or.inr (subset_closure ⟨hx, h₁⟩)
  · intro x hx
    obtain hx | hx := hx
    · exact interior_subset (hsub hx)
    · exact closure_minimal (s := S₂ \ S₁) (fun y hy => hy.1) hS₂ hx

open Classical in
private theorem shell_projection_eq_self_on_frontier
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hfrontier : frontier S₁ = S₁ ∩ closure (S₂ \ S₁))
    (φ : ShellModel ≃ₜ closure (S₂ \ S₁))
    (h0 : frontier S₁ = Subtype.val '' (φ '' {p | (p.2 : ℝ) = 0}))
    (z : Set.Icc (0 : ℝ) 1) (hz : (z : ℝ) = 0) :
    ∀ (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ frontier S₁),
      (φ ((φ.symm (⟨x, hfrontier ▸ hx |>.2⟩ : closure (S₂ \ S₁))).1, z) :
        EuclideanSpace ℝ (Fin 3)) = x := by
  intro x hx
  have hxX : x ∈ closure (S₂ \ S₁) := (hfrontier ▸ hx).2
  obtain ⟨y, ⟨q, hq, hqφ⟩, hxy⟩ := h0 ▸ hx
  have hy : y = (⟨x, hxX⟩ : closure (S₂ \ S₁)) := by
    apply Subtype.ext
    exact hxy
  have hqeq : q = φ.symm (⟨x, hxX⟩ : closure (S₂ \ S₁)) := by
    apply φ.injective
    rw [φ.apply_symm_apply]
    exact hqφ.trans hy
  have hqzero : (q.2 : ℝ) = 0 := hq
  have hqz : q.2 = z := Subtype.ext (hqzero.trans hz.symm)
  have harg : ((φ.symm (⟨x, hxX⟩ : closure (S₂ \ S₁))).1, z) = q := by
    apply Prod.ext
    · exact (congrArg Prod.fst hqeq).symm
    · exact hqz.symm
  change (φ ((φ.symm (⟨x, hxX⟩ : closure (S₂ \ S₁))).1, z) :
    EuclideanSpace ℝ (Fin 3)) = x
  rw [harg]
  exact (congrArg Subtype.val hqφ).trans hxy

open Classical in
private theorem shell_coordinate_zero_on_frontier
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hfrontier : frontier S₁ = S₁ ∩ closure (S₂ \ S₁))
    (φ : ShellModel ≃ₜ closure (S₂ \ S₁))
    (h0 : frontier S₁ = Subtype.val '' (φ '' {p | (p.2 : ℝ) = 0}))
    (z : Set.Icc (0 : ℝ) 1) (hz : (z : ℝ) = 0)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ frontier S₁) :
    (φ.symm (⟨x, hfrontier ▸ hx |>.2⟩ : closure (S₂ \ S₁))).2 = z := by
  have hxX : x ∈ closure (S₂ \ S₁) := (hfrontier ▸ hx).2
  obtain ⟨y, ⟨q, hq, hqφ⟩, hxy⟩ := h0 ▸ hx
  have hy : y = (⟨x, hxX⟩ : closure (S₂ \ S₁)) := by
    apply Subtype.ext
    exact hxy
  have hqeq : q = φ.symm (⟨x, hxX⟩ : closure (S₂ \ S₁)) := by
    apply φ.injective
    rw [φ.apply_symm_apply]
    exact hqφ.trans hy
  apply Subtype.ext
  have hqzero : (q.2 : ℝ) = 0 := hq
  have hzero : ((φ.symm (⟨x, hxX⟩ : closure (S₂ \ S₁))).2 : ℝ) = 0 := by
    rw [← congrArg Prod.snd hqeq]
    exact hqzero
  exact hzero.trans hz.symm

open Classical in
theorem homotopyEquiv_inclusion_of_isToroidalShell
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂)
    (hsub : S₁ ⊆ interior S₂)
    (hshell : IsToroidalShell (closure (S₂ \ S₁)) (frontier S₁) (frontier S₂)) :
    ∃ (e : S₂ ≃ₕ S₁), Function.LeftInverse e
      (⟨Set.inclusion (show S₁ ⊆ S₂ from fun _x hx => interior_subset (hsub hx)),
        continuous_inclusion (show S₁ ⊆ S₂ from fun _x hx => interior_subset (hsub hx))⟩ :
        C(S₁, S₂)) := by
  obtain ⟨φ, h0, -⟩ := hshell
  let X : Set (EuclideanSpace ℝ (Fin 3)) := closure (S₂ \ S₁)
  let U : Set (EuclideanSpace ℝ (Fin 3)) := S₁ ∪ X
  let hfrontier : frontier S₁ = S₁ ∩ X := by
    exact frontier_eq_inter_closure_diff hS₁ hsub
  let hunion : S₂ = U := by
    exact solidTorus_union_shell hS₂ hsub
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
  let g₀ : C(X, EuclideanSpace ℝ (Fin 3)) :=
    { toFun := fun x => (φ ((φ.symm x).1, z) : EuclideanSpace ℝ (Fin 3))
      continuous_toFun := by fun_prop }
  have hg₀ : ∀ x, g₀ x ∈ frontier S₁ := by
    intro x
    rw [h0]
    exact ⟨φ ((φ.symm x).1, z), ⟨((φ.symm x).1, z), rfl, rfl⟩, rfl⟩
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    if hx : x ∈ X then g₀ ⟨x, hx⟩ else x
  have hfX : ContinuousOn f X := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : X.domRestrict f = g₀ := by
      apply funext
      intro x
      change f (x : EuclideanSpace ℝ (Fin 3)) = g₀ x
      simp [f]
    rw [heq]
    exact g₀.continuous
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    Set.piecewise S₁ id f
  have hFcontU : ContinuousOn F U := by
    apply ContinuousOn.piecewise (s := U) (t := S₁)
    · intro x hx
      have hxfront : x ∈ frontier S₁ := hx.2
      have hxX : x ∈ X := (hfrontier ▸ hxfront).2
      have hfx : f x = g₀ ⟨x, hxX⟩ := by simp [f, hxX]
      rw [hfx]
      exact (shell_projection_eq_self_on_frontier hfrontier φ h0 z rfl x hxfront).symm
    · exact continuous_id.continuousOn
    · have hUX : U ∩ closure S₁ᶜ ⊆ X := by
        intro x hx
        obtain hxS₁ | hxX := hx.1
        · have hxfront : x ∈ frontier S₁ := by
            rw [frontier_eq_closure_inter_closure]
            exact ⟨subset_closure hxS₁, hx.2⟩
          exact (hfrontier ▸ hxfront).2
        · exact hxX
      exact hfX.mono hUX
  have hFmap : ∀ x ∈ U, F x ∈ S₁ := by
    intro x hx
    by_cases hxS₁ : x ∈ S₁
    · simp [F, hxS₁]
    · obtain hxX | hxX := hx
      · exact False.elim (hxS₁ hxX)
      · have hfx : f x = g₀ ⟨x, hxX⟩ := by simp [f, hxX]
        rw [show F x = f x by simp [F, hxS₁], hfx]
        exact frontier_subset_iff_isClosed.mpr hS₁ (hg₀ _)
  have hFcontS₂ : ContinuousOn F S₂ := by
    rw [hunion]
    exact hFcontU
  let hS₁S₂ : S₁ ⊆ S₂ := fun x hx => interior_subset (hsub hx)
  let i : C(S₁, S₂) :=
    ⟨Set.inclusion hS₁S₂, continuous_inclusion hS₁S₂⟩
  let r : C(S₂, S₁) :=
    { toFun := fun x => ⟨F x, hFmap x.1 (hunion ▸ x.property)⟩
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp hFcontS₂).subtype_mk _ }
  have hri : Function.LeftInverse r i := by
    intro x
    apply Subtype.ext
    change F (x : EuclideanSpace ℝ (Fin 3)) = x
    simp [F]
  let lerp : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 →
      Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun a b t =>
    ⟨AffineMap.lineMap (a : ℝ) (b : ℝ) (t : ℝ),
      (convex_Icc (0 : ℝ) 1).lineMap_mem a.property b.property t.property⟩
  let H : C(Set.Icc (0 : ℝ) 1 × X, EuclideanSpace ℝ (Fin 3)) :=
    { toFun := fun p =>
        (φ ((φ.symm p.2).1, lerp z (φ.symm p.2).2 p.1) :
          EuclideanSpace ℝ (Fin 3))
      continuous_toFun := by fun_prop }
  let eProd : (Set.Icc (0 : ℝ) 1 × X) ≃ₜ
      ((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ X) :=
    { toFun := fun p =>
        ⟨(p.1, (p.2 : EuclideanSpace ℝ (Fin 3))),
          ⟨Set.mem_univ _, p.2.property⟩⟩
      invFun := fun p =>
        (p.1.1, ⟨p.1.2, p.property.2⟩)
      left_inv := by intro p; rfl
      right_inv := by intro p; apply Subtype.ext; rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let Hf : Set.Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) := fun p =>
    if hx : p.2 ∈ X then H ⟨p.1, ⟨p.2, hx⟩⟩ else p.2
  have hHf : ContinuousOn Hf ((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ X) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let eProdInv : C(((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ X),
        Set.Icc (0 : ℝ) 1 × X) :=
      ⟨eProd.symm, eProd.symm.continuous⟩
    let Hsub : C(((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ X),
        EuclideanSpace ℝ (Fin 3)) := H.comp eProdInv
    have heq : ((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ X).domRestrict Hf = Hsub := by
      apply funext
      intro p
      change Hf (p : Set.Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 3)) = Hsub p
      have hpX : ((p : ((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ X)) :
          Set.Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 3)).2 ∈ X := p.property.2
      dsimp [Hsub, eProdInv]
      change Hf (p : Set.Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 3)) = H (eProd.symm p)
      rw [show Hf (p : Set.Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 3)) =
          H ((p : Set.Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 3)).1,
            ⟨(p : Set.Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 3)).2, hpX⟩) by
        simp [Hf, hpX]]
      congr 1
    rw [heq]
    exact Hsub.continuous
  have hXsub : X ⊆ S₂ := by
    exact closure_minimal (fun y hy => hy.1) hS₂
  let A : Set (Set.Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 3)) :=
    (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ S₁
  let W : Set (Set.Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 3)) :=
    (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ U
  have hWA : W = A ∪ ((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ X) := by
    ext p
    simp only [W, A, mem_prod, mem_univ, true_and, mem_union]
    constructor
    · intro hp
      exact hp.elim Or.inl Or.inr
    · intro hp
      exact hp
  let K : Set.Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) := Set.piecewise A (fun p => p.2) Hf
  have hKcontW : ContinuousOn K W := by
    apply ContinuousOn.piecewise (s := W) (t := A)
    · intro p hp
      have hpfront : p ∈ frontier A := hp.2
      rw [frontier_prod_eq] at hpfront
      have hp2 : p.2 ∈ frontier S₁ := by
        simpa [A] using hpfront
      have hpX : p.2 ∈ X := (hfrontier ▸ hp2).2
      have hzero : lerp z z p.1 = z := by
        apply Subtype.ext
        simp [lerp]
      have hH : H ⟨p.1, ⟨p.2, hpX⟩⟩ = p.2 := by
        change (φ ((φ.symm (⟨p.2, hpX⟩ : X)).1,
          lerp z (φ.symm (⟨p.2, hpX⟩ : X)).2 p.1) :
            EuclideanSpace ℝ (Fin 3)) = p.2
        rw [shell_coordinate_zero_on_frontier hfrontier φ h0 z rfl p.2 hp2]
        have hzero : lerp z z p.1 = z := by
          apply Subtype.ext
          simp [lerp]
        rw [hzero]
        exact shell_projection_eq_self_on_frontier hfrontier φ h0 z rfl p.2 hp2
      change p.2 = Hf p
      rw [show Hf p = H ⟨p.1, ⟨p.2, hpX⟩⟩ by simp [Hf, hpX], hH]
    · exact continuous_snd.continuousOn
    · have hWAcomp : W ∩ closure Aᶜ ⊆
          (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ X := by
        intro p hp
        have hAc : Aᶜ = (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ S₁ᶜ := by
          ext q
          simp [A]
        rw [hAc, closure_prod_eq] at hp
        obtain hpS₁ | hpX := hp.1.2
        · have hpfront : p.2 ∈ frontier S₁ := by
            rw [frontier_eq_closure_inter_closure]
            exact ⟨subset_closure hpS₁, hp.2.2⟩
          exact ⟨Set.mem_univ _, (hfrontier ▸ hpfront).2⟩
        · exact ⟨Set.mem_univ _, hpX⟩
      exact hHf.mono hWAcomp
  have hKmap : ∀ p ∈ W, K p ∈ S₂ := by
    intro p hp
    by_cases hpS₁ : p.2 ∈ S₁
    · rw [show K p = p.2 by simp [K, A, hpS₁]]
      exact hS₁S₂ hpS₁
    · have hpX : p.2 ∈ X := by
        obtain hpU := hp.2
        exact hpU.resolve_left hpS₁
      have hHX : H ⟨p.1, ⟨p.2, hpX⟩⟩ ∈ X := by
        change (φ ((φ.symm (⟨p.2, hpX⟩ : X)).1,
          lerp z (φ.symm (⟨p.2, hpX⟩ : X)).2 p.1) :
            EuclideanSpace ℝ (Fin 3)) ∈ X
        exact (φ _).property
      rw [show K p = Hf p by simp [K, A, hpS₁]]
      rw [show Hf p = H ⟨p.1, ⟨p.2, hpX⟩⟩ by simp [Hf, hpX]]
      exact hXsub hHX
  let P₂ : Set (Set.Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 3)) :=
    (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ S₂
  have hP₂W : P₂ ⊆ W := by
    intro p hp
    exact ⟨Set.mem_univ _, hunion ▸ hp.2⟩
  have hKcontP₂ : ContinuousOn K P₂ := hKcontW.mono hP₂W
  let eP₂ : (Set.Icc (0 : ℝ) 1 × S₂) ≃ₜ P₂ :=
    { toFun := fun p =>
        ⟨(p.1, (p.2 : EuclideanSpace ℝ (Fin 3))),
          ⟨Set.mem_univ _, p.2.property⟩⟩
      invFun := fun p =>
        (p.1.1, ⟨p.1.2, p.property.2⟩)
      left_inv := by intro p; rfl
      right_inv := by intro p; apply Subtype.ext; rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eP₂CM : C(Set.Icc (0 : ℝ) 1 × S₂, P₂) :=
    ⟨eP₂, eP₂.continuous⟩
  let KP₂ : C(P₂, EuclideanSpace ℝ (Fin 3)) :=
    ⟨P₂.domRestrict K, hKcontP₂.domRestrict⟩
  let K₂E : C(Set.Icc (0 : ℝ) 1 × S₂, EuclideanSpace ℝ (Fin 3)) :=
    KP₂.comp eP₂CM
  let K₂ : C(Set.Icc (0 : ℝ) 1 × S₂, S₂) :=
    { toFun := fun p =>
        ⟨K₂E p, hKmap (eP₂ p) (hP₂W (eP₂ p).property)⟩
      continuous_toFun := K₂E.continuous.subtype_mk _ }
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by constructor <;> norm_num⟩
  have hKzero : ∀ x : S₂, K (t₀, (x : EuclideanSpace ℝ (Fin 3))) = F x := by
    intro x
    by_cases hxS₁ : (x : EuclideanSpace ℝ (Fin 3)) ∈ S₁
    · simp [K, F, A, t₀, hxS₁]
    · have hxX : (x : EuclideanSpace ℝ (Fin 3)) ∈ X := by
        have hxU : (x : EuclideanSpace ℝ (Fin 3)) ∈ U := by
          rw [← hunion]
          exact x.property
        exact hxU.resolve_left hxS₁
      have hlerp : lerp z (φ.symm (⟨(x : EuclideanSpace ℝ (Fin 3)), hxX⟩ : X)).2 t₀ = z := by
        apply Subtype.ext
        simp [lerp, t₀]
      have hHzero : H ⟨t₀, ⟨(x : EuclideanSpace ℝ (Fin 3)), hxX⟩⟩ =
          g₀ ⟨(x : EuclideanSpace ℝ (Fin 3)), hxX⟩ := by
        change (φ ((φ.symm (⟨(x : EuclideanSpace ℝ (Fin 3)), hxX⟩ : X)).1,
          lerp z (φ.symm (⟨(x : EuclideanSpace ℝ (Fin 3)), hxX⟩ : X)).2 t₀) :
            EuclideanSpace ℝ (Fin 3)) = g₀ ⟨(x : EuclideanSpace ℝ (Fin 3)), hxX⟩
        rw [hlerp]
        rfl
      change K (t₀, (x : EuclideanSpace ℝ (Fin 3))) = F x
      rw [show K (t₀, (x : EuclideanSpace ℝ (Fin 3))) =
          Hf (t₀, (x : EuclideanSpace ℝ (Fin 3))) by simp [K, A, hxS₁]]
      rw [show Hf (t₀, (x : EuclideanSpace ℝ (Fin 3))) =
          H ⟨t₀, ⟨(x : EuclideanSpace ℝ (Fin 3)), hxX⟩⟩ by simp [Hf, hxX], hHzero]
      simp [F, f, hxS₁, hxX]
  have hKone : ∀ x : S₂, K (t₁, (x : EuclideanSpace ℝ (Fin 3))) = x := by
    intro x
    by_cases hxS₁ : (x : EuclideanSpace ℝ (Fin 3)) ∈ S₁
    · simp [K, t₁, A, hxS₁]
    · have hxX : (x : EuclideanSpace ℝ (Fin 3)) ∈ X := by
        have hxU : (x : EuclideanSpace ℝ (Fin 3)) ∈ U := by
          rw [← hunion]
          exact x.property
        exact hxU.resolve_left hxS₁
      have hlerp : lerp z (φ.symm (⟨(x : EuclideanSpace ℝ (Fin 3)), hxX⟩ : X)).2 t₁ =
          (φ.symm (⟨(x : EuclideanSpace ℝ (Fin 3)), hxX⟩ : X)).2 := by
        apply Subtype.ext
        simp [lerp, t₁]
      have hHone : H ⟨t₁, ⟨(x : EuclideanSpace ℝ (Fin 3)), hxX⟩⟩ = x := by
        change (φ ((φ.symm (⟨(x : EuclideanSpace ℝ (Fin 3)), hxX⟩ : X)).1,
          lerp z (φ.symm (⟨(x : EuclideanSpace ℝ (Fin 3)), hxX⟩ : X)).2 t₁) :
            EuclideanSpace ℝ (Fin 3)) = x
        rw [hlerp]
        exact congrArg Subtype.val (φ.apply_symm_apply
          (⟨(x : EuclideanSpace ℝ (Fin 3)), hxX⟩ : X))
      change K (t₁, (x : EuclideanSpace ℝ (Fin 3))) = x
      rw [show K (t₁, (x : EuclideanSpace ℝ (Fin 3))) =
          Hf (t₁, (x : EuclideanSpace ℝ (Fin 3))) by simp [K, A, hxS₁]]
      rw [show Hf (t₁, (x : EuclideanSpace ℝ (Fin 3))) =
          H ⟨t₁, ⟨(x : EuclideanSpace ℝ (Fin 3)), hxX⟩⟩ by simp [Hf, hxX], hHone]
  have hleft : (r.comp i).Homotopic (ContinuousMap.id S₁) := by
    have heq : r.comp i = ContinuousMap.id S₁ := by
      apply ContinuousMap.ext
      intro x
      exact hri x
    rw [heq]
  have hright : (i.comp r).Homotopic (ContinuousMap.id S₂) := by
    refine ⟨{
      toFun := fun p => K₂ p
      continuous_toFun := K₂.continuous_toFun
      map_zero_left := by
        intro x
        apply Subtype.ext
        change K (t₀, (x : EuclideanSpace ℝ (Fin 3))) =
          (i (r x) : EuclideanSpace ℝ (Fin 3))
        rw [hKzero]
        rfl
      map_one_left := by
        intro x
        apply Subtype.ext
        change K (t₁, (x : EuclideanSpace ℝ (Fin 3))) =
          (ContinuousMap.id S₂ x : EuclideanSpace ℝ (Fin 3))
        rw [hKone]
        rfl }⟩
  let e : S₂ ≃ₕ S₁ :=
    { toFun := r
      invFun := i
      left_inv := hright
      right_inv := hleft }
  refine ⟨e, ?_⟩
  simpa [e, i, hS₁S₂] using hri

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Moise308NestedShell.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Moise308Nested.lean ======
section


open Set
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

private noncomputable abbrev DiskModel := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
private noncomputable abbrev CircleModel := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

private noncomputable def circleModelHomeomorph : Circle ≃ₜ CircleModel := by
  let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.isometryOfOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ)
  refine
    { toFun := fun z =>
        ⟨e z, by
          apply mem_sphere_zero_iff_norm.mpr
          rw [e.norm_map]
          exact Circle.norm_coe z⟩
      invFun := fun y =>
        ⟨e.symm y, by
          change e.symm (y : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere (0 : ℂ) 1
          apply mem_sphere_zero_iff_norm.mpr
          rw [e.symm.norm_map]
          exact mem_sphere_zero_iff_norm.mp y.property⟩
      left_inv := by
        intro z
        apply Subtype.ext
        exact e.symm_apply_apply z
      right_inv := by
        intro y
        apply Subtype.ext
        exact e.apply_symm_apply y
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

private noncomputable def fundamentalGroupSolidTorusEquivInt
  {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsTopologicalSolidTorus S) (x : S) :
    FundamentalGroup S x ≃* Multiplicative ℤ := by
  let φ : S ≃ₜ (DiskModel × CircleModel) := Classical.choice hS
  let p : DiskModel := ⟨0, by simp⟩
  let e₁ : S ≃ₕ (DiskModel × CircleModel) := φ.toHomotopyEquiv
  let e₂ : (DiskModel × CircleModel) ≃ₕ (CircleModel × DiskModel) :=
    (Homeomorph.prodComm DiskModel CircleModel).toHomotopyEquiv
  let e₃ : (CircleModel × DiskModel) ≃ₕ CircleModel :=
    DifferentialGeometry.HomotopyEquiv.productConvex CircleModel
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) p
  let e₄ : CircleModel ≃ₕ Circle := circleModelHomeomorph.symm.toHomotopyEquiv
  let e := e₁.trans (e₂.trans (e₃.trans e₄))
  let q : Path (e x) (1 : Circle) := PathConnectedSpace.somePath _ _
  exact
    (DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
        e x (e x) rfl).trans
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).trans
        DifferentialGeometry.Topology.fundamentalGroupCircleEquivInt)

open Classical in
private theorem spine_homotopy_equiv
    {S J : Set (EuclideanSpace ℝ (Fin 3))} (hJ : IsSpine S J) (hJS : J ⊆ S) :
    ∃ (e : S ≃ₕ J), Function.LeftInverse e
      (⟨Set.inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)) := by
  obtain ⟨φ, p, hp, hJset⟩ := hJ
  let p' : DiskModel := ⟨p, interior_subset hp⟩
  let i : C(J, S) :=
    ⟨Set.inclusion hJS, continuous_inclusion hJS⟩
  let j : CircleModel ≃ₜ J :=
    { toFun := fun q =>
        ⟨(φ (p', q) : EuclideanSpace ℝ (Fin 3)), by
          rw [hJset]
          exact ⟨φ (p', q), ⟨(p', q), rfl, rfl⟩, rfl⟩⟩
      invFun := fun y =>
        (φ.symm (⟨(y : EuclideanSpace ℝ (Fin 3)), hJS y.property⟩ : S)).2
      left_inv := by
        intro q
        apply Subtype.ext
        change ((φ.symm (φ (p', q))).2 : EuclideanSpace ℝ (Fin 2)) = q
        exact congrArg Subtype.val (congrArg Prod.snd (φ.symm_apply_apply (p', q)))
      right_inv := by
        intro y
        let ys : S := ⟨(y : EuclideanSpace ℝ (Fin 3)), hJS y.property⟩
        have hy : (y : EuclideanSpace ℝ (Fin 3)) ∈
            Subtype.val '' (φ '' {q | q.1 = p}) := hJset ▸ y.property
        obtain ⟨z, ⟨q, hq, hqφ⟩, hyz⟩ := hy
        have hzy : z = ys := by
          apply Subtype.ext
          exact hyz
        have hqeq : q = φ.symm ys := by
          apply φ.injective
          rw [φ.apply_symm_apply]
          exact hqφ.trans hzy
        have hqp : q.1 = p' := Subtype.ext hq
        have harg : (p', (φ.symm ys).2) = q := by
          apply Prod.ext
          · exact hqp.symm
          · exact (congrArg Prod.snd hqeq).symm
        apply Subtype.ext
        change (φ (p', (φ.symm ys).2) : EuclideanSpace ℝ (Fin 3)) = y
        rw [harg]
        exact (congrArg Subtype.val hqφ).trans hyz }
  let e₁ : S ≃ₕ (DiskModel × CircleModel) := φ.symm.toHomotopyEquiv
  let e₂ : (DiskModel × CircleModel) ≃ₕ (CircleModel × DiskModel) :=
    (Homeomorph.prodComm DiskModel CircleModel).toHomotopyEquiv
  let e₃ : (CircleModel × DiskModel) ≃ₕ CircleModel :=
    DifferentialGeometry.HomotopyEquiv.productConvex CircleModel
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) p'
  let e₄ : CircleModel ≃ₕ J := j.toHomotopyEquiv
  let e := e₁.trans (e₂.trans (e₃.trans e₄))
  refine ⟨e, ?_⟩
  intro x
  have hx : (x : EuclideanSpace ℝ (Fin 3)) ∈
      Subtype.val '' (φ '' {q | q.1 = p}) := hJset ▸ x.property
  obtain ⟨y, ⟨q, hq, hqφ⟩, hxy⟩ := hx
  have hqeq : q = φ.symm (⟨(x : EuclideanSpace ℝ (Fin 3)), hJS x.property⟩ : S) := by
    apply φ.injective
    rw [φ.apply_symm_apply]
    exact hqφ.trans (Subtype.ext hxy)
  have hqp : q.1 = p' := Subtype.ext hq
  simp only [ContinuousMap.coe_mk]
  apply Subtype.ext
  change (φ (p', (φ.symm (⟨(x : EuclideanSpace ℝ (Fin 3)), hJS x.property⟩ : S)).2) :
      EuclideanSpace ℝ (Fin 3)) = x
  have harg : (p', (φ.symm (⟨(x : EuclideanSpace ℝ (Fin 3)), hJS x.property⟩ : S)).2) = q := by
    apply Prod.ext
    · exact hqp.symm
    · exact (congrArg Prod.snd hqeq).symm
  rw [harg]
  exact (congrArg Subtype.val hqφ).trans hxy

open Classical in
theorem fundamentalGroup_map_inclusion_bijective_of_isSpine
    {S J : Set (EuclideanSpace ℝ (Fin 3))} (hJ : IsSpine S J) (hJS : J ⊆ S) :
    ∀ x : J, Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)) x) := by
  obtain ⟨e, hri⟩ := spine_homotopy_equiv hJ hJS
  intro x
  let i : C(J, S) :=
    ⟨Set.inclusion hJS, continuous_inclusion hJS⟩
  have hi := _root_.DifferentialGeometry.Topology.fundamentalGroup_mapOfEq_leftInverse
    i e.toFun hri x
  have he :=
    _root_.DifferentialGeometry.Topology.fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
      e (i x) x (hri x)
  refine ⟨hi.injective, ?_⟩
  intro a
  exact ⟨FundamentalGroup.mapOfEq e.toFun (hri x) a, he.1 (hi _)⟩

private theorem fundamentalGroup_map_comp
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : X) :
    FundamentalGroup.map (g.comp f) x =
      (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) := by
  apply MonoidHom.ext
  intro p
  obtain ⟨p⟩ := p
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.mk (p.map (g.comp f).continuous) =
      Path.Homotopic.Quotient.mk ((p.map f.continuous).map g.continuous)
    congr 1

private theorem subset_of_isSpine
    {S J : Set (EuclideanSpace ℝ (Fin 3))} (hJ : IsSpine S J) : J ⊆ S := by
  obtain ⟨φ, _p, _hp, hJset⟩ := hJ
  intro x hx
  rw [hJset] at hx
  obtain ⟨_y, ⟨q, _hq, _hqφ⟩, _hxy⟩ := hx
  rw [← _hxy, ← _hqφ]
  exact (φ q).property

private theorem bijective_addMonoidHom_of_generator_eq
    (f : ℤ →+ ℤ) (h : f 1 = 1 ∨ f 1 = -1) : Function.Bijective f := by
  rcases h with h | h
  · have hf : f = AddMonoidHom.id ℤ := AddMonoidHom.ext_int h
    rw [hf]
    exact Function.bijective_id
  · constructor
    · intro x y hxy
      have h' := congrArg (fun z : ℤ => -z) hxy
      simpa [AddMonoidHom.apply_int, h] using h'
    · intro y
      refine ⟨-y, ?_⟩
      simp [AddMonoidHom.apply_int, h]

private theorem bijective_addMonoidHoms_of_bijective_comp
    (f g : ℤ →+ ℤ) (hcomp : Function.Bijective (g.comp f)) :
    Function.Bijective f ∧ Function.Bijective g := by
  obtain ⟨n, hn⟩ := hcomp.2 1
  have hpow : (g.comp f) n = n * (g.comp f) 1 := by
    rw [AddMonoidHom.apply_int]
    simp
  have hprod : (g.comp f) 1 * n = 1 := by
    calc
      (g.comp f) 1 * n = n * (g.comp f) 1 := mul_comm _ _
      _ = (g.comp f) n := hpow.symm
      _ = 1 := hn
  have hgen : (g.comp f) 1 = 1 ∨ (g.comp f) 1 = -1 := by
    exact Int.eq_one_or_neg_one_of_mul_eq_one hprod
  have hfactor : f 1 * g 1 = 1 ∨ f 1 * g 1 = -1 := by
    have hfg : g (f 1) = f 1 * g 1 := by
      rw [AddMonoidHom.apply_int]
      simp
    rcases hgen with h | h
    · exact Or.inl (hfg.symm.trans h)
    · exact Or.inr (hfg.symm.trans h)
  have hfgen : f 1 = 1 ∨ f 1 = -1 := by
    rcases hfactor with h | h
    · exact (Int.eq_one_or_neg_one_of_mul_eq_one' h).elim
        (fun q => Or.inl q.1) (fun q => Or.inr q.1)
    · exact (Int.eq_one_or_neg_one_of_mul_eq_neg_one' h).elim
        (fun q => Or.inl q.1) (fun q => Or.inr q.1)
  have hggen : g 1 = 1 ∨ g 1 = -1 := by
    rcases hfactor with h | h
    · exact (Int.eq_one_or_neg_one_of_mul_eq_one' h).elim
        (fun q => Or.inl q.2) (fun q => Or.inr q.2)
    · exact (Int.eq_one_or_neg_one_of_mul_eq_neg_one' h).elim
        (fun q => Or.inr q.2) (fun q => Or.inl q.2)
  exact ⟨bijective_addMonoidHom_of_generator_eq f hfgen,
    bijective_addMonoidHom_of_generator_eq g hggen⟩

private theorem bijective_cyclicMonoidHoms_of_bijective_comp
    (f g : Multiplicative ℤ →* Multiplicative ℤ)
    (hcomp : Function.Bijective (g.comp f)) :
    Function.Bijective f ∧ Function.Bijective g := by
  let fa : ℤ →+ ℤ := MonoidHom.toAdditiveRight f
  let ga : ℤ →+ ℤ := MonoidHom.toAdditiveRight g
  have hfg : MonoidHom.toAdditiveRight (g.comp f) = ga.comp fa := by
    apply AddMonoidHom.ext_int
    rfl
  have hcomp' : Function.Bijective (ga.comp fa) := by
    rw [← hfg]
    exact hcomp
  obtain ⟨hfa, hga⟩ := bijective_addMonoidHoms_of_bijective_comp fa ga hcomp'
  have hf : Function.Bijective f := by
    have heq : (f : Multiplicative ℤ → Multiplicative ℤ) =
        (Multiplicative.ofAdd : ℤ → Multiplicative ℤ) ∘ fa ∘
          (Multiplicative.toAdd : Multiplicative ℤ → ℤ) := by
      rfl
    rw [heq]
    exact Multiplicative.ofAdd.bijective.comp
      (hfa.comp Multiplicative.toAdd.bijective)
  have hg : Function.Bijective g := by
    have heq : (g : Multiplicative ℤ → Multiplicative ℤ) =
        (Multiplicative.ofAdd : ℤ → Multiplicative ℤ) ∘ ga ∘
          (Multiplicative.toAdd : Multiplicative ℤ → ℤ) := by
      rfl
    rw [heq]
    exact Multiplicative.ofAdd.bijective.comp
      (hga.comp Multiplicative.toAdd.bijective)
  exact ⟨hf, hg⟩

private theorem bijective_of_cyclic_conjugate
    {G H : Type} [Group G] [Group H]
    (eG : G ≃* Multiplicative ℤ) (eH : H ≃* Multiplicative ℤ)
    (f : G →* H)
    (hf : Function.Bijective
      (eH.toMonoidHom.comp (f.comp eG.symm.toMonoidHom))) :
    Function.Bijective f := by
  let f' := eH.toMonoidHom.comp (f.comp eG.symm.toMonoidHom)
  have heq : (f : G → H) =
      (eH.symm : Multiplicative ℤ → H) ∘ f' ∘
        (eG : G → Multiplicative ℤ) := by
    funext x
    simp [f']
  rw [heq]
  exact eH.symm.bijective.comp (hf.comp eG.bijective)

private theorem bijective_of_cyclic_factorization
    {G H K : Type} [Group G] [Group H] [Group K]
    (eG : G ≃* Multiplicative ℤ) (eH : H ≃* Multiplicative ℤ)
    (eK : K ≃* Multiplicative ℤ) (f : G →* H) (g : H →* K)
    (hcomp : Function.Bijective (g.comp f)) :
    Function.Bijective f ∧ Function.Bijective g := by
  let f' := eH.toMonoidHom.comp (f.comp eG.symm.toMonoidHom)
  let g' := eK.toMonoidHom.comp (g.comp eH.symm.toMonoidHom)
  have hconj : Function.Bijective (g'.comp f') := by
    have heq : g'.comp f' =
        eK.toMonoidHom.comp ((g.comp f).comp eG.symm.toMonoidHom) := by
      apply MonoidHom.ext
      intro z
      simp [f', g']
    rw [heq]
    exact eK.bijective.comp (hcomp.comp eG.symm.bijective)
  obtain ⟨hf', hg'⟩ := bijective_cyclicMonoidHoms_of_bijective_comp f' g' hconj
  exact ⟨bijective_of_cyclic_conjugate eG eH f hf',
    bijective_of_cyclic_conjugate eH eK g hg'⟩

open Classical in
def Moise308Nested : Prop :=
  ∀ (S₁ S S₂ J : Set (EuclideanSpace ℝ (Fin 3))),
    IsTopologicalSolidTorus S₁ → IsTopologicalSolidTorus S₂ → IsCombinatorialSolidTorus S →
    S₁ ⊆ interior S → S ⊆ interior S₂ →
    IsToroidalShell (closure (S₂ \ S₁)) (frontier S₁) (frontier S₂) →
    IsSpine S₁ J → ∀ hJS : J ⊆ S, ∀ x : J,
      Function.Bijective (FundamentalGroup.map
        (⟨Set.inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)) x)

open Classical in
private theorem isCompact_of_isTopologicalSolidTorus_nested
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsTopologicalSolidTorus S) :
    IsCompact S := by
  let φ : S ≃ₜ (DiskModel × CircleModel) := Classical.choice hS
  let _ : CompactSpace S := φ.symm.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

open Classical in
private theorem fundamentalGroup_map_inclusion_bijective_of_nested
    {S₁ S S₂ J : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₁ : IsTopologicalSolidTorus S₁) (hS₂ : IsTopologicalSolidTorus S₂)
    (hS : IsCombinatorialSolidTorus S) (hS₁S : S₁ ⊆ interior S)
    (hSS₂ : S ⊆ interior S₂)
    (hshell : IsToroidalShell (closure (S₂ \ S₁)) (frontier S₁) (frontier S₂))
    (hJ : IsSpine S₁ J) :
    ∀ hJS : J ⊆ S, ∀ x : J,
      Function.Bijective (FundamentalGroup.map
        (⟨Set.inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)) x) := by
  intro hJS x
  let hJ₁ : J ⊆ S₁ := subset_of_isSpine hJ
  let h₁S : S₁ ⊆ S := fun y hy => interior_subset (hS₁S hy)
  let hSsub₂ : S ⊆ S₂ := fun y hy => interior_subset (hSS₂ hy)
  let h₁₂ : S₁ ⊆ interior S₂ := fun y hy => hSS₂ (h₁S hy)
  let iJ₁ : C(J, S₁) := ⟨Set.inclusion hJ₁, continuous_inclusion hJ₁⟩
  let i₁₂ : C(S₁, S₂) :=
    ⟨Set.inclusion (h₁₂.trans interior_subset),
      continuous_inclusion (h₁₂.trans interior_subset)⟩
  let iJS : C(J, S) := ⟨Set.inclusion hJS, continuous_inclusion hJS⟩
  let iSS₂ : C(S, S₂) := ⟨Set.inclusion hSsub₂, continuous_inclusion hSsub₂⟩
  let iJ₂ : C(J, S₂) := iSS₂.comp iJS
  have hiJ₁ : Function.Bijective (FundamentalGroup.map iJ₁ x) :=
    fundamentalGroup_map_inclusion_bijective_of_isSpine hJ hJ₁ x
  have hclosed₁ : IsClosed S₁ :=
    (isCompact_of_isTopologicalSolidTorus_nested hS₁).isClosed
  have hclosed₂ : IsClosed S₂ :=
    (isCompact_of_isTopologicalSolidTorus_nested hS₂).isClosed
  obtain ⟨eShell, heShell⟩ :=
    homotopyEquiv_inclusion_of_isToroidalShell hclosed₁ hclosed₂ h₁₂ hshell
  have hi₁₂ : Function.Bijective (FundamentalGroup.map i₁₂ (iJ₁ x)) :=
    DifferentialGeometry.Topology.bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      eShell i₁₂ heShell (iJ₁ x)
  have hiJ₂ : Function.Bijective (FundamentalGroup.map iJ₂ x) := by
    have heq : i₁₂.comp iJ₁ = iJ₂ := by
      apply ContinuousMap.ext
      intro z
      rfl
    rw [← heq, fundamentalGroup_map_comp]
    exact hi₁₂.comp hiJ₁
  obtain ⟨eSpine, heSpine⟩ := spine_homotopy_equiv hJ hJ₁
  let eJ : FundamentalGroup J x ≃* Multiplicative ℤ :=
    (DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
      eSpine.symm x (eSpine.symm x) rfl).trans
      (fundamentalGroupSolidTorusEquivInt hS₁ (eSpine.symm x))
  let eS : FundamentalGroup S (iJS x) ≃* Multiplicative ℤ :=
    fundamentalGroupSolidTorusEquivInt hS.1 (iJS x)
  let eS₂ : FundamentalGroup S₂ (iJ₂ x) ≃* Multiplicative ℤ :=
    fundamentalGroupSolidTorusEquivInt hS₂ (iJ₂ x)
  let f : FundamentalGroup J x →* FundamentalGroup S (iJS x) :=
    FundamentalGroup.map iJS x
  let g : FundamentalGroup S (iJS x) →* FundamentalGroup S₂ (iJ₂ x) :=
    FundamentalGroup.map iSS₂ (iJS x)
  have hfg : Function.Bijective f ∧ Function.Bijective g := by
    apply bijective_of_cyclic_factorization eJ eS eS₂ f g
    have heq : g.comp f = FundamentalGroup.map iJ₂ x := by
      simpa [f, g, iJ₂] using (fundamentalGroup_map_comp iJS iSS₂ x).symm
    rw [heq]
    exact hiJ₂
  exact hfg.1

theorem moise308Nested : Moise308Nested := by
  intro S₁ S S₂ J hS₁ hS₂ hS hS₁S hSS₂ hshell hJ
  exact fundamentalGroup_map_inclusion_bijective_of_nested hS₁ hS₂ hS hS₁S hSS₂
    hshell hJ

open Classical in
theorem fundamentalGroup_map_inclusion_bijective_of_isSpine_of_isTopologicalSolidTorus
    {S T J : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsTopologicalSolidTorus S) (hT : IsTopologicalSolidTorus T)
    (hST : S ⊆ interior T) (hJ : IsSpine T J) (hJS : J ⊆ S) :
    ∀ x : J, Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)) x) := by
  intro x
  let hJT : J ⊆ T := hJS.trans (hST.trans interior_subset)
  let hST' : S ⊆ T := hST.trans interior_subset
  let iJS : C(J, S) := ⟨Set.inclusion hJS, continuous_inclusion hJS⟩
  let iST : C(S, T) := ⟨Set.inclusion hST', continuous_inclusion hST'⟩
  let iJT : C(J, T) := iST.comp iJS
  have hiJT : Function.Bijective (FundamentalGroup.map iJT x) := by
    have hi := fundamentalGroup_map_inclusion_bijective_of_isSpine hJ hJT x
    have heq :
        (⟨Set.inclusion hJT, continuous_inclusion hJT⟩ : C(J, T)) = iJT := by
      apply ContinuousMap.ext
      intro z
      rfl
    rw [← heq]
    exact hi
  obtain ⟨eSpine, _heSpine⟩ := spine_homotopy_equiv hJ hJT
  let eJ : FundamentalGroup J x ≃* Multiplicative ℤ :=
    (DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
      eSpine.symm x (eSpine.symm x) rfl).trans
      (fundamentalGroupSolidTorusEquivInt hT (eSpine.symm x))
  let eS : FundamentalGroup S (iJS x) ≃* Multiplicative ℤ :=
    fundamentalGroupSolidTorusEquivInt hS (iJS x)
  let eT : FundamentalGroup T (iJT x) ≃* Multiplicative ℤ :=
    fundamentalGroupSolidTorusEquivInt hT (iJT x)
  let f : FundamentalGroup J x →* FundamentalGroup S (iJS x) :=
    FundamentalGroup.map iJS x
  let g : FundamentalGroup S (iJS x) →* FundamentalGroup T (iJT x) :=
    FundamentalGroup.map iST (iJS x)
  have hfg : Function.Bijective f ∧ Function.Bijective g := by
    apply bijective_of_cyclic_factorization eJ eS eT f g
    have heq : g.comp f = FundamentalGroup.map iJT x := by
      simpa [f, g, iJT] using (fundamentalGroup_map_comp iJS iST x).symm
    rw [heq]
    exact hiJT
  exact hfg.1

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Moise308Nested.lean ======
