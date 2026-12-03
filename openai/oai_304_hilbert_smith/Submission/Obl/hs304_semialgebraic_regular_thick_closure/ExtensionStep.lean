import Submission.Obl.hs304_semialgebraic_regular_thick_closure.ConstantFrames

/-!
# Extensions and retracts of constant sheaves

In an exact sequence `F₁ → F₂ → E → F₃ → F₄` of real sheaves whose four outer
terms are constant on a preconnected open set `W`, the middle term is constant
on a neighbourhood of any given point of `W`: sections of the cokernel come from
`F₂`, and sections of the kernel are lifted near the point. A retract of a sheaf
constant on a preconnected open set is constant on it.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_regular_thick_closure

open CategoryTheory TopologicalSpace Opposite TopCat
open Submission.Lib.HS304SheafWitt

noncomputable section

variable {X : TopCat.{0}}

theorem stalkL_zero_of_comp {F G H : RealSheaf X} {φ : F ⟶ G} {ψ : G ⟶ H} (h : φ ≫ ψ = 0)
    (x : X) (v : F.presheaf.stalk x) : stalkL ψ x (stalkL φ x v) = 0 := by
  rw [← stalkL_comp, h]
  change ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).map (0 : F.presheaf ⟶ H.presheaf)).hom v = 0
  rw [Functor.map_zero]
  rfl

theorem mem_finset_inf_opens {q : ℕ} (N : Fin q → Opens X) (x : X) :
    x ∈ Finset.univ.inf N ↔ ∀ i, x ∈ N i := by
  rw [← SetLike.mem_coe, Opens.coe_finset_inf]
  simp

/-- The extension step for constant sheaves. -/
theorem isConstOn_of_exact {F₁ F₂ E F₃ F₄ : RealSheaf X} {W : Opens X}
    (hW : IsPreconnected (W : Set X))
    (α : F₁ ⟶ F₂) (β : F₂ ⟶ E) (γ : E ⟶ F₃) (δ : F₃ ⟶ F₄)
    (hαβ : α ≫ β = 0) (hβγ : β ≫ γ = 0) (hγδ : γ ≫ δ = 0)
    (e₂ : ∀ x, x ∈ W → ∀ v, stalkL β x v = 0 → ∃ u, stalkL α x u = v)
    (eE : ∀ x, x ∈ W → ∀ v, stalkL γ x v = 0 → ∃ u, stalkL β x u = v)
    (e₃ : ∀ x, x ∈ W → ∀ v, stalkL δ x v = 0 → ∃ u, stalkL γ x u = v)
    (h₁ : IsConstOn F₁ W) (h₂ : IsConstOn F₂ W) (h₃ : IsConstOn F₃ W)
    (h₄ : IsConstOn F₄ W) (x₀ : X) (hx₀ : x₀ ∈ W) :
    ∃ N : Opens X, x₀ ∈ N ∧ N ≤ W ∧ ∀ W' : Opens X, W' ≤ N → IsConstOn E W' := by
  classical
  obtain ⟨ι₁, _, s₁, hs₁⟩ := h₁
  obtain ⟨ι₂, _, s₂, hs₂⟩ := h₂
  obtain ⟨ι₃, _, s₃, hs₃⟩ := h₃
  obtain ⟨ι₄, _, s₄, hs₄⟩ := h₄
  obtain ⟨g, hg⟩ := IsFrame.exists_linearMap hW hs₁ hs₂ α
  obtain ⟨h, hh⟩ := IsFrame.exists_linearMap hW hs₃ hs₄ δ
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range g)
  let bC := Module.finBasis ℝ C
  let bK := Module.finBasis ℝ (LinearMap.ker h)
  let p := Module.finrank ℝ C
  let q := Module.finrank ℝ (LinearMap.ker h)
  -- the lifted kernel sections
  have hlift : ∀ l : Fin q, ∃ (N : Opens X) (hNW : N ≤ W) (_ : x₀ ∈ N)
      (τ : E.presheaf.obj (op N)),
      appL γ N τ = resL F₃ hNW (Fintype.linearCombination ℝ s₃ (bK l : ι₃ → ℝ)) := by
    intro l
    set z := Fintype.linearCombination ℝ s₃ (bK l : ι₃ → ℝ) with hz
    have hδz : appL δ W z = 0 := by
      rw [hz, hh, (LinearMap.mem_ker.mp (bK l).2), map_zero]
    have hδg : stalkL δ x₀ (germL F₃ W x₀ hx₀ z) = 0 := by
      rw [stalkL_germ, hδz, map_zero]
    obtain ⟨u, hu⟩ := e₃ x₀ hx₀ _ hδg
    obtain ⟨N₁, hN₁W, hx₁, τ₁, hτ₁⟩ := exists_germ_eq_le E x₀ hx₀ u
    set σ := appL γ N₁ τ₁ - resL F₃ hN₁W z with hσ
    have hσ0 : germL F₃ N₁ x₀ hx₁ σ = 0 := by
      rw [hσ, map_sub, ← stalkL_germ, hτ₁, hu, germL_resL, sub_self]
    obtain ⟨N₂, hN₂, hx₂, hres⟩ := exists_res_eq_zero F₃ x₀ hx₁ σ hσ0
    refine ⟨N₂, hN₂.trans hN₁W, hx₂, resL E hN₂ τ₁, ?_⟩
    rw [hσ, map_sub, sub_eq_zero] at hres
    rw [appL_resL, hres]
    change (F₃.presheaf.map (homOfLE hN₁W).op ≫ F₃.presheaf.map (homOfLE hN₂).op).hom z = _
    rw [← Functor.map_comp]
    rfl
  choose Nl hNlW hxNl τ hτ using hlift
  refine ⟨W ⊓ Finset.univ.inf Nl, ⟨hx₀, (mem_finset_inf_opens Nl x₀).mpr hxNl⟩,
    inf_le_left, ?_⟩
  intro W' hW'
  have hW'W : W' ≤ W := hW'.trans inf_le_left
  have hW'N : ∀ l, W' ≤ Nl l := fun l => (hW'.trans inf_le_right).trans
    (Finset.inf_le (Finset.mem_univ l))
  -- the frame of `E` on `W'`
  let S : Fin p ⊕ Fin q → E.presheaf.obj (op W') := fun i => match i with
    | Sum.inl k => resL E hW'W (appL β W (Fintype.linearCombination ℝ s₂ (bC k : ι₂ → ℝ)))
    | Sum.inr l => resL E (hW'N l) (τ l)
  refine ⟨Fin p ⊕ Fin q, inferInstance, S, ?_⟩
  intro y hy
  have hyW : y ∈ W := hW'W hy
  have hyN : ∀ l, y ∈ Nl l := fun l => hW'N l hy
  -- coordinates at `y`
  have germ_inl : ∀ k, germL E W' y hy (S (Sum.inl k)) =
      stalkL β y (hs₂.equiv y hyW (bC k : ι₂ → ℝ)) := by
    intro k
    simp only [S]
    rw [germL_resL, ← stalkL_germ, IsFrame.equiv_apply]
  have germ_inr : ∀ l, stalkL γ y (germL E W' y hy (S (Sum.inr l))) =
      hs₃.equiv y hyW (bK l : ι₃ → ℝ) := by
    intro l
    simp only [S]
    rw [germL_resL, stalkL_germ, hτ, germL_resL, IsFrame.equiv_apply]
  have hα : ∀ c, stalkL α y (hs₁.equiv y hyW c) = hs₂.equiv y hyW (g c) := by
    intro c
    rw [IsFrame.equiv_apply, stalkL_germ, hg, IsFrame.equiv_apply]
  have hδ : ∀ c, stalkL δ y (hs₃.equiv y hyW c) = hs₄.equiv y hyW (h c) := by
    intro c
    rw [IsFrame.equiv_apply, stalkL_germ, hh, IsFrame.equiv_apply]
  have hfg : ∀ c : Fin p ⊕ Fin q → ℝ, frameGerm E S y hy c =
      stalkL β y (hs₂.equiv y hyW (∑ k, c (Sum.inl k) • (bC k : ι₂ → ℝ))) +
        ∑ l, c (Sum.inr l) • germL E W' y hy (S (Sum.inr l)) := by
    intro c
    have e1 : frameGerm E S y hy c = ∑ i, c i • germL E W' y hy (S i) := by
      simp only [frameGerm, LinearMap.coe_comp, Function.comp_apply,
        Fintype.linearCombination_apply, map_sum, map_smul]
    have e2 : stalkL β y (hs₂.equiv y hyW (∑ k, c (Sum.inl k) • (bC k : ι₂ → ℝ))) =
        ∑ k, c (Sum.inl k) • germL E W' y hy (S (Sum.inl k)) := by
      simp only [map_sum, map_smul, germ_inl]
    rw [e1, e2, Fintype.sum_sum_type]
  have hγfg : ∀ c : Fin p ⊕ Fin q → ℝ, stalkL γ y (frameGerm E S y hy c) =
      hs₃.equiv y hyW (∑ l, c (Sum.inr l) • (bK l : ι₃ → ℝ)) := by
    intro c
    rw [hfg, map_add, stalkL_zero_of_comp hβγ, zero_add, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, germ_inr, map_smul]
  constructor
  · -- injectivity
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hB : ∑ l, c (Sum.inr l) • (bK l : ι₃ → ℝ) = 0 := by
      have := hγfg c
      rw [hc, map_zero] at this
      exact (hs₃.equiv y hyW).injective (by rw [← this, map_zero])
    have hBc : ∀ l, c (Sum.inr l) = 0 := by
      have hB' : ∑ l, c (Sum.inr l) • bK l = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, Submodule.coe_zero]
        simpa only [Submodule.coe_smul] using hB
      exact Fintype.linearIndependent_iff.mp bK.linearIndependent _ hB'
    have hA0 : stalkL β y (hs₂.equiv y hyW (∑ k, c (Sum.inl k) • (bC k : ι₂ → ℝ))) = 0 := by
      have := hfg c
      rw [hc] at this
      rw [this]
      simp [hBc]
    obtain ⟨u, hu⟩ := e₂ y hyW _ hA0
    have hA : ∑ k, c (Sum.inl k) • (bC k : ι₂ → ℝ) ∈ LinearMap.range g := by
      refine ⟨(hs₁.equiv y hyW).symm u, ?_⟩
      apply (hs₂.equiv y hyW).injective
      rw [← hα, LinearEquiv.apply_symm_apply, hu]
    have hAC : ∑ k, c (Sum.inl k) • (bC k : ι₂ → ℝ) ∈ C :=
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (bC k).2
    have hA' : ∑ k, c (Sum.inl k) • (bC k : ι₂ → ℝ) = 0 := by
      have := hC.disjoint.le_bot ⟨hA, hAC⟩
      simpa using this
    have hAc : ∀ k, c (Sum.inl k) = 0 := by
      have hA'' : ∑ k, c (Sum.inl k) • bC k = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, Submodule.coe_zero]
        simpa only [Submodule.coe_smul] using hA'
      exact Fintype.linearIndependent_iff.mp bC.linearIndependent _ hA''
    funext i
    cases i with
    | inl k => exact hAc k
    | inr l => exact hBc l
  · -- surjectivity
    intro v
    set w' := (hs₃.equiv y hyW).symm (stalkL γ y v) with hw'
    have hhw : w' ∈ LinearMap.ker h := by
      rw [LinearMap.mem_ker]
      apply (hs₄.equiv y hyW).injective
      rw [← hδ, hw', LinearEquiv.apply_symm_apply, stalkL_zero_of_comp hγδ, map_zero]
    set b := bK.repr ⟨w', hhw⟩ with hb
    have hw'sum : ∑ l, b l • (bK l : ι₃ → ℝ) = w' := by
      have h1 := congrArg Subtype.val (bK.sum_repr ⟨w', hhw⟩)
      rw [Submodule.coe_sum] at h1
      simpa only [Submodule.coe_smul, hb] using h1
    set v₁ := ∑ l, b l • germL E W' y hy (S (Sum.inr l)) with hv₁
    have hγv₁ : stalkL γ y v₁ = stalkL γ y v := by
      have e1 : stalkL γ y v₁ = ∑ l, b l • hs₃.equiv y hyW (bK l : ι₃ → ℝ) := by
        rw [hv₁, map_sum]
        simp only [map_smul, germ_inr]
      have e2 : hs₃.equiv y hyW (∑ l, b l • (bK l : ι₃ → ℝ)) =
          ∑ l, b l • hs₃.equiv y hyW (bK l : ι₃ → ℝ) := by
        simp only [map_sum, map_smul]
      rw [e1, ← e2, hw'sum, hw', LinearEquiv.apply_symm_apply]
    have hker : stalkL γ y (v - v₁) = 0 := by rw [map_sub, hγv₁, sub_self]
    obtain ⟨u, hu⟩ := eE y hyW _ hker
    set u' := (hs₂.equiv y hyW).symm u with hu'
    have hsup : u' ∈ LinearMap.range g ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨r, hr, cpart, hcpart, hrc⟩ := Submodule.mem_sup.mp hsup
    obtain ⟨z, rfl⟩ := hr
    set a := bC.repr ⟨cpart, hcpart⟩ with ha
    have hcsum : ∑ k, a k • (bC k : ι₂ → ℝ) = cpart := by
      have h1 := congrArg Subtype.val (bC.sum_repr ⟨cpart, hcpart⟩)
      rw [Submodule.coe_sum] at h1
      simpa only [Submodule.coe_smul, ha] using h1
    refine ⟨fun i => match i with | Sum.inl k => a k | Sum.inr l => b l, ?_⟩
    rw [hfg]
    simp only
    rw [hcsum, ← hv₁]
    have hβu : stalkL β y (hs₂.equiv y hyW cpart) = v - v₁ := by
      have h1 : stalkL β y (hs₂.equiv y hyW u') = v - v₁ := by
        rw [hu', LinearEquiv.apply_symm_apply, hu]
      rw [← hrc, map_add, map_add, ← hα, stalkL_zero_of_comp hαβ, zero_add] at h1
      exact h1
    rw [hβu, sub_add_cancel]

/-- A retract of a sheaf constant on a preconnected open set is constant on it. -/
theorem isConstOn_of_retract {A Y : RealSheaf X} {W : Opens X}
    (hW : IsPreconnected (W : Set X)) (i : A ⟶ Y) (r : Y ⟶ A) (hir : i ≫ r = 𝟙 A)
    (hY : IsConstOn Y W) : IsConstOn A W := by
  classical
  obtain ⟨ι, _, s, hs⟩ := hY
  obtain ⟨ε, hε⟩ := IsFrame.exists_linearMap hW hs hs (r ≫ i)
  let R := LinearMap.range ε
  let bR := Module.finBasis ℝ R
  let S : Fin (Module.finrank ℝ R) → A.presheaf.obj (op W) :=
    fun k => appL r W (Fintype.linearCombination ℝ s (bR k : ι → ℝ))
  refine ⟨Fin (Module.finrank ℝ R), inferInstance, S, ?_⟩
  intro y hy
  have hεy : ∀ c, stalkL i y (stalkL r y (hs.equiv y hy c)) = hs.equiv y hy (ε c) := by
    intro c
    rw [← stalkL_comp, IsFrame.equiv_apply, stalkL_germ, hε, IsFrame.equiv_apply]
  have hri : ∀ v, stalkL r y (stalkL i y v) = v := by
    intro v
    rw [← stalkL_comp, hir, stalkL_id]
  have hfg : ∀ c, frameGerm A S y hy c =
      stalkL r y (hs.equiv y hy (∑ k, c k • (bR k : ι → ℝ))) := by
    intro c
    have e1 : frameGerm A S y hy c = ∑ k, c k • germL A W y hy (S k) := by
      simp only [frameGerm, LinearMap.coe_comp, Function.comp_apply,
        Fintype.linearCombination_apply, map_sum, map_smul]
    have e2 : ∀ k, germL A W y hy (S k) = stalkL r y (hs.equiv y hy (bR k : ι → ℝ)) := by
      intro k
      simp only [S]
      rw [IsFrame.equiv_apply, stalkL_germ]
    rw [e1, map_sum, map_sum]
    simp only [map_smul, e2]
  -- `ε` is the identity on its range
  have hεR : ∀ w ∈ R, ε w = w := by
    rintro _ ⟨c, rfl⟩
    apply (hs.equiv y hy).injective
    rw [← hεy, ← hεy, hri]
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    rw [hfg] at hc
    have hw : ∑ k, c k • (bR k : ι → ℝ) ∈ R :=
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (bR k).2
    have h0 : ∑ k, c k • (bR k : ι → ℝ) = 0 := by
      apply (hs.equiv y hy).injective
      rw [← hεR _ hw, ← hεy, hc, map_zero, map_zero]
    have h0' : ∑ k, c k • bR k = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      simpa only [Submodule.coe_smul] using h0
    funext k
    exact Fintype.linearIndependent_iff.mp bR.linearIndependent _ h0' k
  · intro a
    set w := (hs.equiv y hy).symm (stalkL i y a) with hw
    have hwR : ε w ∈ R := ⟨w, rfl⟩
    set c := bR.repr ⟨ε w, hwR⟩ with hc
    have hcsum : ∑ k, c k • (bR k : ι → ℝ) = ε w := by
      have h1 := congrArg Subtype.val (bR.sum_repr ⟨ε w, hwR⟩)
      rw [Submodule.coe_sum] at h1
      simpa only [Submodule.coe_smul, hc] using h1
    refine ⟨c, ?_⟩
    rw [hfg, hcsum, ← hεy, hw, LinearEquiv.apply_symm_apply, hri, hri]

end

end Submission.Obl.hs304_semialgebraic_regular_thick_closure
