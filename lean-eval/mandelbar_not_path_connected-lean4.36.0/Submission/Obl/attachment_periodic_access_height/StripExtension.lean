import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.ParabolicCritical

/-!
# Continuing an inverse Fatou coordinate along a strip

Let `p` be a polynomial, `B` an open set of regular values over which `p` is a covering map, and
`Θ` an injective holomorphic map of the half-strip `H₀ = {R < Re ξ, |Im ξ| < h}` with
`p ∘ Θ = Θ ∘ (· + 1)`. Suppose every point whose orbit reaches `Θ (H₀)` lies in `B`
(`havoid`). Then `Θ` continues to an injective holomorphic `χ` on the whole strip
`{|Im ξ| < h}` with `p ∘ χ = χ ∘ (· + 1)` (`exists_strip_extension`).

Proof: extend one unit to the left at a time by lifting `ξ ↦ ψ (ξ + 1)` through the covering
(the half-strips are convex), as in `exists_critical_point_in_basin`; lifts are unique because `p` is
locally injective at points over `B`.
-/

open Complex Filter Topology Set Function Metric Polynomial

namespace Submission.Obl.attachment_periodic_access_height

theorem exists_strip_extension (p : ℂ[X]) {B : Set ℂ} (hBo : IsOpen B)
    (hcov : IsCoveringMapOn p.eval B) (hcrit : ∀ w : ℂ, p.eval w ∈ B → p.derivative.eval w ≠ 0)
    {Θ : ℂ → ℂ} {R h : ℝ} (hh : 0 < h)
    (hΘd : DifferentiableOn ℂ Θ {ξ : ℂ | R < ξ.re ∧ |ξ.im| < h})
    (hΘi : InjOn Θ {ξ : ℂ | R < ξ.re ∧ |ξ.im| < h})
    (hΘF : ∀ ξ : ℂ, R < ξ.re → |ξ.im| < h → p.eval (Θ ξ) = Θ (ξ + 1))
    (havoid : ∀ (w ξ : ℂ) (n : ℕ), R < ξ.re → |ξ.im| < h → p.eval^[n] w = Θ ξ → w ∈ B) :
    ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ {ξ : ℂ | |ξ.im| < h} ∧
      InjOn χ {ξ : ℂ | |ξ.im| < h} ∧
      (∀ ξ : ℂ, |ξ.im| < h → p.eval (χ ξ) = χ (ξ + 1)) ∧
      (∀ ξ : ℂ, R < ξ.re → |ξ.im| < h → χ ξ = Θ ξ) := by
  set H : ℕ → Set ℂ := fun n => {ξ : ℂ | R - (n : ℝ) < ξ.re ∧ |ξ.im| < h} with hHdef
  have hHmem : ∀ (n : ℕ) (ξ : ℂ), ξ ∈ H n ↔ R - (n : ℝ) < ξ.re ∧ |ξ.im| < h :=
    fun _ _ => Iff.rfl
  have hH0 : ∀ ξ : ℂ, ξ ∈ H 0 ↔ R < ξ.re ∧ |ξ.im| < h := by intro ξ; rw [hHmem]; simp
  have hHconv : ∀ n, Convex ℝ (H n) := by
    intro n
    have e : H n = Complex.reLm ⁻¹' Ioi (R - n) ∩ Complex.imLm ⁻¹' Ioo (-h) h := by
      ext ξ
      simp only [hHdef, mem_ofPred_eq, mem_inter_iff, mem_preimage, Complex.reLm_coe,
        Complex.imLm_coe, mem_Ioi, mem_Ioo, abs_lt]
    rw [e]
    exact ((convex_Ioi _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)
  have hHo : ∀ n, IsOpen (H n) := fun n =>
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hHmono : ∀ {m n : ℕ}, m ≤ n → H m ⊆ H n := by
    intro m n hmn ξ hξ
    rw [hHmem] at hξ ⊢
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact ⟨by linarith [hξ.1], hξ.2⟩
  have hshift : ∀ (n : ℕ) (ξ : ℂ), ξ ∈ H (n + 1) → ξ + 1 ∈ H n := by
    intro n ξ hξ
    rw [hHmem] at hξ ⊢
    rw [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    push_cast at hξ
    exact ⟨by linarith [hξ.1], hξ.2⟩
  have hshiftn : ∀ (n : ℕ) (ξ : ℂ), ξ ∈ H n → ξ + 1 ∈ H n := by
    intro n ξ hξ
    rw [hHmem] at hξ ⊢
    rw [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    exact ⟨by linarith [hξ.1], hξ.2⟩
  set ξ₀ : ℂ := ((R + 1 : ℝ) : ℂ) with hξ₀
  have hξ₀H : ξ₀ ∈ H 0 := (hH0 ξ₀).mpr ⟨by rw [hξ₀, Complex.ofReal_re]; linarith,
    by rw [hξ₀, Complex.ofReal_im, abs_zero]; exact hh⟩
  -- the covering over `B` and local injectivity
  set A : Set ℂ := p.eval ⁻¹' B with hA
  have hcovA : IsCoveringMap (B.restrictPreimage p.eval) := hcov.isCoveringMap_restrictPreimage
  have hinj : ∀ x ∈ A, ∃ V ∈ 𝓝 x, InjOn p.eval V := by
    intro x hx
    obtain ⟨e, hxe, heq⟩ := isLocalHomeomorphOn_eval p (U := A) (fun w hw => hcrit w hw) x hx
    exact ⟨e.source, e.open_source.mem_nhds hxe, heq ▸ e.injOn⟩
  -- extensions to the left
  set Good : ℕ → (ℂ → ℂ) → Prop := fun n ψ => (∀ ξ ∈ H n, ψ ξ ∈ B) ∧
    DifferentiableOn ℂ ψ (H n) ∧ (∀ ξ ∈ H n, p.eval (ψ ξ) = ψ (ξ + 1)) ∧ EqOn ψ Θ (H 0)
    with hGood
  have hres : ∀ {m n : ℕ} {ψ : ℂ → ℂ}, m ≤ n → Good n ψ → Good m ψ := by
    intro m n ψ hmn ⟨h1, h2, h3, h4⟩
    exact ⟨fun ξ hξ => h1 ξ (hHmono hmn hξ), h2.mono (hHmono hmn),
      fun ξ hξ => h3 ξ (hHmono hmn hξ), h4⟩
  -- iterating the conjugacy down to `H 0`
  have hiter : ∀ n ψ, (∀ ξ ∈ H n, p.eval (ψ ξ) = ψ (ξ + 1)) → EqOn ψ Θ (H 0) →
      ∀ ξ ∈ H n, p.eval^[n] (ψ ξ) = Θ (ξ + n) := by
    intro n ψ hψF hψΘ
    have hξj : ∀ j : ℕ, ∀ ξ ∈ H n, ξ + j ∈ H n := by
      intro j
      induction j with
      | zero => intro ξ hξ; simpa using hξ
      | succ i ihi =>
        intro ξ hξ
        have := hshiftn n _ (ihi ξ hξ)
        push_cast
        rwa [← add_assoc]
    have key : ∀ j : ℕ, ∀ ξ ∈ H n, p.eval^[j] (ψ ξ) = ψ (ξ + j) := by
      intro j
      induction j with
      | zero => intro ξ _; simp
      | succ j ih =>
        intro ξ hξ
        rw [Function.iterate_succ_apply', ih ξ hξ, hψF _ (hξj j ξ hξ)]
        push_cast
        ring_nf
    intro ξ hξ
    rw [key n ξ hξ]
    apply hψΘ
    rw [hH0]
    rw [hHmem] at hξ
    refine ⟨?_, ?_⟩
    · rw [Complex.add_re, Complex.natCast_re]; linarith [hξ.1]
    · rw [Complex.add_im, Complex.natCast_im, add_zero]; exact hξ.2
  have huniq : ∀ n ψ₁ ψ₂, Good n ψ₁ → Good n ψ₂ → EqOn ψ₁ ψ₂ (H n) := by
    intro n
    induction n with
    | zero =>
      intro ψ₁ ψ₂ h₁ h₂ ξ hξ
      rw [h₁.2.2.2 hξ, h₂.2.2.2 hξ]
    | succ n ih =>
      intro ψ₁ ψ₂ h₁ h₂
      have hn := ih ψ₁ ψ₂ (hres (Nat.le_succ n) h₁) (hres (Nat.le_succ n) h₂)
      refine eqOn_of_comp_eq hinj (hHconv (n + 1)).isPreconnected h₁.2.1.continuousOn
        h₂.2.1.continuousOn (fun ξ hξ => ?_) (fun ξ hξ => ?_) (hHmono (Nat.zero_le _) hξ₀H) ?_
      · show p.eval (ψ₁ ξ) ∈ B
        rw [h₁.2.2.1 ξ hξ]
        exact h₁.1 _ (hshiftn _ _ hξ)
      · rw [h₁.2.2.1 ξ hξ, h₂.2.2.1 ξ hξ, hn (hshift n ξ hξ)]
      · rw [h₁.2.2.2 hξ₀H, h₂.2.2.2 hξ₀H]
  have hstep : ∀ n ψ, Good n ψ → ∃ ψ', Good (n + 1) ψ' := by
    intro n ψ hψ
    obtain ⟨hψB, hψd, hψF, hψΘ⟩ := hψ
    set S : Set ℂ := H (n + 1) with hS
    have hξ₀S : ξ₀ ∈ S := hHmono (Nat.zero_le _) hξ₀H
    have : ContractibleSpace S := (hHconv (n + 1)).contractibleSpace ⟨ξ₀, hξ₀S⟩
    have : LocallyPathConnectedSpace S := (hHo (n + 1)).locallyPathConnectedSpace
    have hgc : Continuous (fun ξ : S => ψ ((ξ : ℂ) + 1)) :=
      hψd.continuousOn.comp_continuous (continuous_subtype_val.add continuous_const)
        (fun ξ => hshift n _ ξ.2)
    let gS : C(S, B) := ⟨fun ξ => ⟨ψ ((ξ : ℂ) + 1), hψB _ (hshift n _ ξ.2)⟩, hgc.subtype_mk _⟩
    have hξ₀n : ξ₀ ∈ H n := hHmono (Nat.zero_le _) hξ₀H
    have hψξ₀A : ψ ξ₀ ∈ p.eval ⁻¹' B := by
      show p.eval (ψ ξ₀) ∈ B
      rw [hψF ξ₀ hξ₀n]
      exact hψB _ (hshiftn _ _ hξ₀n)
    have he : (B.restrictPreimage p.eval) ⟨ψ ξ₀, hψξ₀A⟩ = gS ⟨ξ₀, hξ₀S⟩ :=
      Subtype.ext (hψF ξ₀ hξ₀n)
    obtain ⟨Λ, ⟨hΛ0, hΛ⟩, -⟩ := hcovA.existsUnique_continuousMap_lifts gS ⟨ξ₀, hξ₀S⟩ _ he
    classical
    set ψ' : ℂ → ℂ := fun ξ => if h : ξ ∈ S then ((Λ ⟨ξ, h⟩ : p.eval ⁻¹' B) : ℂ) else ψ ξ
      with hψ'def
    have hψ'S : ∀ ξ (h : ξ ∈ S), ψ' ξ = ((Λ ⟨ξ, h⟩ : p.eval ⁻¹' B) : ℂ) := fun ξ h => by
      rw [hψ'def]
      exact dite_eq_left h
    have hψ'A : ∀ ξ ∈ S, ψ' ξ ∈ A := fun ξ h => by
      rw [hψ'S ξ h]
      exact (Λ ⟨ξ, h⟩).2
    have hψ'F : ∀ ξ ∈ S, p.eval (ψ' ξ) = ψ (ξ + 1) := by
      intro ξ h
      rw [hψ'S ξ h]
      exact congrArg Subtype.val (congrFun hΛ ⟨ξ, h⟩)
    have hψ'c : ContinuousOn ψ' S := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : S.domRestrict ψ' = fun ξ : S => ((Λ ξ : p.eval ⁻¹' B) : ℂ) := by
        funext ξ
        exact hψ'S ξ ξ.2
      rw [this]
      exact continuous_subtype_val.comp Λ.continuous
    have hψ'eq : EqOn ψ' ψ (H n) := by
      refine eqOn_of_comp_eq hinj (hHconv n).isPreconnected
        (hψ'c.mono (hHmono (Nat.le_succ n))) hψd.continuousOn
        (fun ξ h => hψ'A ξ (hHmono (Nat.le_succ n) h)) (fun ξ h => ?_) hξ₀n ?_
      · rw [hψ'F ξ (hHmono (Nat.le_succ n) h), hψF ξ h]
      · rw [hψ'S ξ₀ hξ₀S, hΛ0]
    have hψ'd : DifferentiableOn ℂ ψ' S := by
      intro ξ hξ
      have hne := hcrit _ (hψ'A ξ hξ)
      have hs := p.hasStrictDerivAt (ψ' ξ)
      have hLd := (HasStrictDerivAt.hasDerivAt (hs.to_localInverse hne)).differentiableAt
      have hgd : DifferentiableAt ℂ (fun ξ' => ψ (ξ' + 1)) ξ := by
        have h1 : DifferentiableAt ℂ ψ (ξ + 1) :=
          hψd.differentiableAt ((hHo n).mem_nhds (hshift n ξ hξ))
        exact h1.comp ξ (differentiableAt_id.add_const 1)
      have heq : ψ' =ᶠ[𝓝 ξ] fun ξ' =>
          hs.localInverse p.eval (p.derivative.eval (ψ' ξ)) (ψ' ξ) hne (ψ (ξ' + 1)) := by
        have h1 := (hψ'c.continuousAt ((hHo (n + 1)).mem_nhds hξ)).eventually
          (hs.eventually_left_inverse hne)
        filter_upwards [h1, (hHo (n + 1)).mem_nhds hξ] with ξ' h1 h2
        rw [← hψ'F ξ' h2]
        exact h1.symm
      have hcomp : DifferentiableAt ℂ (fun ξ' =>
          hs.localInverse p.eval (p.derivative.eval (ψ' ξ)) (ψ' ξ) hne (ψ (ξ' + 1))) ξ := by
        refine DifferentiableAt.comp ξ ?_ hgd
        rw [← hψ'F ξ hξ]
        exact hLd
      exact (hcomp.congr_of_eventuallyEq heq).differentiableWithinAt
    have hψ'F' : ∀ ξ ∈ S, p.eval (ψ' ξ) = ψ' (ξ + 1) := by
      intro ξ h
      rw [hψ'F ξ h, hψ'eq (hshift n ξ h)]
    have hψ'Θ : EqOn ψ' Θ (H 0) := fun ξ h => by
      rw [hψ'eq (hHmono (Nat.zero_le n) h)]
      exact hψΘ h
    refine ⟨ψ', ?_, hψ'd, hψ'F', hψ'Θ⟩
    -- the values avoid the critical values: their orbits reach `Θ (H 0)`
    intro ξ hξ
    have h1 := hiter (n + 1) ψ' hψ'F' hψ'Θ ξ hξ
    rw [hHmem] at hξ
    refine havoid (ψ' ξ) (ξ + ((n + 1 : ℕ) : ℂ)) (n + 1) ?_ ?_ h1
    · rw [Complex.add_re, Complex.natCast_re]; linarith [hξ.1]
    · rw [Complex.add_im, Complex.natCast_im, add_zero]; exact hξ.2
  have hgood : ∀ n, ∃ ψ, Good n ψ := by
    intro n
    induction n with
    | zero =>
      refine ⟨Θ, fun ξ h => ?_, hΘd.mono (fun ξ h => (hH0 ξ).mp h),
        fun ξ h => hΘF ξ ((hH0 ξ).mp h).1 ((hH0 ξ).mp h).2, fun _ _ => rfl⟩
      exact havoid (Θ ξ) ξ 0 ((hH0 ξ).mp h).1 ((hH0 ξ).mp h).2 rfl
    | succ n ih =>
      obtain ⟨ψ, hψ⟩ := ih
      exact hstep n ψ hψ
  choose ψs hψs using hgood
  have hcons : ∀ n m ξ, ξ ∈ H n → ξ ∈ H m → ψs n ξ = ψs m ξ := by
    intro n m ξ hn hm
    rcases le_total n m with h | h
    · exact huniq n _ _ (hψs n) (hres h (hψs m)) hn
    · exact huniq m _ _ (hres h (hψs n)) (hψs m) hm
  set N : ℂ → ℕ := fun ξ => ⌈R - ξ.re⌉₊ + 1 with hNdef
  have hN : ∀ ξ : ℂ, |ξ.im| < h → ξ ∈ H (N ξ) := by
    intro ξ hξ
    rw [hHmem]
    refine ⟨?_, hξ⟩
    have := Nat.le_ceil (R - ξ.re)
    simp only [hNdef]
    push_cast
    linarith
  set χ : ℂ → ℂ := fun ξ => ψs (N ξ) ξ with hχdef
  have hχloc : ∀ ξ : ℂ, |ξ.im| < h → χ =ᶠ[𝓝 ξ] ψs (N ξ) := by
    intro ξ hξ
    filter_upwards [(hHo (N ξ)).mem_nhds (hN ξ hξ)] with ξ' h
    exact hcons _ _ ξ' (hN ξ' ((hHmem _ _).mp h).2) h
  have hstrip_open : IsOpen {ξ : ℂ | |ξ.im| < h} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hχΘ : ∀ ξ : ℂ, R < ξ.re → |ξ.im| < h → χ ξ = Θ ξ := by
    intro ξ h1 h2
    have hξ0 : ξ ∈ H 0 := (hH0 ξ).mpr ⟨h1, h2⟩
    exact (hcons _ 0 ξ (hN ξ h2) hξ0).trans ((hψs 0).2.2.2 hξ0)
  have hχF : ∀ ξ : ℂ, |ξ.im| < h → p.eval (χ ξ) = χ (ξ + 1) := by
    intro ξ hξ
    have h1 := (hψs (N ξ)).2.2.1 ξ (hN ξ hξ)
    have hξ1 : |(ξ + 1).im| < h := by rw [Complex.add_im, Complex.one_im, add_zero]; exact hξ
    rw [show χ ξ = ψs (N ξ) ξ from rfl, h1]
    exact hcons _ _ _ (hshiftn _ _ (hN ξ hξ)) (hN _ hξ1)
  refine ⟨χ, fun ξ hξ => ?_, fun ξ hξ ξ' hξ' he => ?_, hχF, hχΘ⟩
  · exact (((hψs (N ξ)).2.1.differentiableAt ((hHo (N ξ)).mem_nhds (hN ξ hξ))).congr_of_eventuallyEq
      (hχloc ξ hξ)).differentiableWithinAt
  · -- injectivity: push both points into `H 0`
    set n := max (N ξ) (N ξ') with hn
    have hξn : ξ ∈ H n := hHmono (le_max_left _ _) (hN ξ hξ)
    have hξ'n : ξ' ∈ H n := hHmono (le_max_right _ _) (hN ξ' hξ')
    have e1 : χ ξ = ψs n ξ := hcons _ _ ξ (hN ξ hξ) hξn
    have e2 : χ ξ' = ψs n ξ' := hcons _ _ ξ' (hN ξ' hξ') hξ'n
    have h1 := hiter n (ψs n) (hψs n).2.2.1 (hψs n).2.2.2 ξ hξn
    have h2 := hiter n (ψs n) (hψs n).2.2.1 (hψs n).2.2.2 ξ' hξ'n
    rw [← e1] at h1
    rw [← e2, ← he, h1] at h2
    have hm : ∀ ζ ∈ H n, ζ + n ∈ {ξ : ℂ | R < ξ.re ∧ |ξ.im| < h} := by
      intro ζ hζ
      rw [hHmem] at hζ
      refine ⟨?_, ?_⟩
      · rw [Complex.add_re, Complex.natCast_re]; linarith [hζ.1]
      · rw [Complex.add_im, Complex.natCast_im, add_zero]; exact hζ.2
    have := hΘi (hm ξ hξn) (hm ξ' hξ'n) h2
    linear_combination this

end Submission.Obl.attachment_periodic_access_height
