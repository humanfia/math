import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC2__bw_cone_geometry.Parameters
import Submission.Obl.SphereFlow__PIC2__bw_deform_algebra
import Submission.Obl.SphereFlow__PIC2__pic2_ricci_cone
import Submission.Obl.SphereFlow__PIC2__bw_cone_orthogonal_invariant
import Submission.Obl.SphereFlow__PIC2__bw_cone_stability
import Submission.Obl.SphereFlow__PIC2__strict_pic2_margin
import Submission.Obl.SphereFlow__PIC2__bw_cone_capture
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC2.bw_cone_geometry`

Glue of the split of o026 (see `.lot/notes` and the split's `PROOF.md`). The frozen
objects are named below (`Alg`, `rnd`, `Ric`, `Scal`, `Pic`, `Deform`, `Cone`, ...);
`deform s` and `cones s` of the statement are `Deform (bwA n s) (bwB s)` and
`Cone (bwA n s) (bwB s) (bwP n s)` by unfolding. The six children are restated
through these names, then the geometry is assembled from `bw_deform_algebra`,
`pic2_ricci_cone` and `bw_cone_orthogonal_invariant`, stability is
`bw_cone_stability` at the explicit parameters, and the capture combines
`strict_pic2_margin`, `bw_cone_capture` and the smallness of the parameters near 0.
-/

namespace Submission.Obl.SphereFlow__PIC2__bw_cone_geometry

open Filter Topology

/-- Four-tensors on `ℝⁿ`. -/
abbrev Ten (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

variable {n : ℕ}

/-- The algebraic curvature identities. -/
def Alg (R : Ten n) : Prop :=
  (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧
    ∀ i j k l, R i j k l + R j k i l + R k i j l = 0

/-- The round tensor `I`. -/
def rnd (n : ℕ) : Ten n := fun i j k l =>
  (if i = k then 1 else 0) * (if j = l then 1 else 0) -
    (if i = l then 1 else 0) * (if j = k then 1 else 0)

/-- Ricci contraction. -/
def Ric (R : Ten n) : Fin n → Fin n → ℝ := fun i j => ∑ k, R i k j k

/-- Scalar contraction. -/
def Scal (R : Ten n) : ℝ := ∑ i, ∑ j, R i j i j

/-- The PIC2 test expression. -/
def picTest (R : Ten n) (e : Fin 4 → Fin n → ℝ) (a b : ℝ) : ℝ :=
  (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) +
    a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) +
    b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) +
    a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) -
    2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l)

/-- Nonnegative PIC2 (with the algebraic identities). -/
def Pic (R : Ten n) : Prop :=
  Alg R ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) →
    ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ picTest R e a b

/-- Strict PIC2 (with the algebraic identities). -/
def StrictPic (R : Ten n) : Prop :=
  Alg R ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) →
    ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 < picTest R e a b

/-- The Ricci pinching condition `Ric ≥ p scal / n`. -/
def RicP (p : ℝ) (S : Ten n) : Prop :=
  ∀ v : Fin n → ℝ, p * Scal S / (n : ℝ) * (∑ i, v i * v i) ≤ ∑ i, ∑ j, Ric S i j * v i * v j

/-- The deformation `L_{α,β}` on all four-tensors. -/
noncomputable def Deform (α β : ℝ) (R : Ten n) : Ten n := fun i j k l =>
  R i j k l + β * (Ric R i k * (if j = l then 1 else 0) - Ric R i l * (if j = k then 1 else 0) -
    Ric R j k * (if i = l then 1 else 0) + Ric R j l * (if i = k then 1 else 0)) +
    (2 * (α - β) * Scal R / (n : ℝ)) * rnd n i j k l

/-- The undeformed cone `D_p`. -/
def Base (p : ℝ) : Set (Ten n) := {S | Pic S ∧ RicP p S}

/-- The deformed cone `L_{α,β}(D_p)`. -/
def Cone (α β p : ℝ) : Set (Ten n) := {R | ∃ S, Pic S ∧ RicP p S ∧ R = Deform α β S}

/-- Invariance under matrices with orthonormal rows. -/
def OInv (F : Set (Ten n)) : Prop :=
  ∀ A : Fin n → Fin n → ℝ, (∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0) →
    ∀ R ∈ F, (fun i j k l => ∑ a, ∑ b, ∑ c, ∑ d, A i a * A j b * A k c * A l d * R a b c d) ∈ F

/-- Uniform shifted compact-section stability. -/
def Stab (C : ℝ → Set (Ten n)) : Prop :=
  ∀ α β : ℝ, 0 < α → α ≤ β → ∀ N : ℝ, 0 < N → ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    ∀ s ∈ Set.Icc α β, ∀ R, R + rnd n ∈ C s → Scal R ≤ N → R + (2 : ℝ) • rnd n ∈ C (s + η)

/-! ## The children, through these names -/

section children

variable (hn : 4 ≤ n)
include hn

lemma algebra :
    (∀ α β : ℝ, Continuous (Deform (n := n) α β)) ∧
    (∀ α β : ℝ, ∀ R S : Ten n, Deform α β (R + S) = Deform α β R + Deform α β S) ∧
    (∀ α β c : ℝ, ∀ R : Ten n, Deform α β (c • R) = c • Deform α β R) ∧
    (∀ α β : ℝ, ∀ R : Ten n, ∀ i j : Fin n, Ric (Deform α β R) i j =
      (1 + ((n : ℝ) - 2) * β) * Ric R i j +
        (β + 2 * ((n : ℝ) - 1) * (α - β) / (n : ℝ)) * Scal R * (if i = j then 1 else 0)) ∧
    (∀ α β : ℝ, ∀ R : Ten n, Scal (Deform α β R) = (1 + 2 * ((n : ℝ) - 1) * α) * Scal R) ∧
    (∀ α β α' β' : ℝ, ∀ R : Ten n, Deform α' β' (Deform α β R) =
      Deform (α + α' + 2 * ((n : ℝ) - 1) * α * α') (β + β' + ((n : ℝ) - 2) * β * β') R) ∧
    (∀ α β : ℝ, Deform α β (rnd n) = (1 + 2 * ((n : ℝ) - 1) * α) • rnd n) ∧
    (∀ α β : ℝ, ∀ R : Ten n, Alg R → Alg (Deform α β R)) ∧
    (∀ R : Ten n, Deform 0 0 R = R) :=
  Submission.SphereFlow.PIC2.bw_deform_algebra n hn

lemma baseCone : ∀ p : ℝ, p ≤ 1 → IsClosed (Base (n := n) p) ∧
    (∀ S ∈ Base (n := n) p, ∀ T ∈ Base (n := n) p, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      x • S + y • T ∈ Base (n := n) p) ∧ rnd n ∈ Base (n := n) p :=
  Submission.SphereFlow.PIC2.pic2_ricci_cone n hn

lemma orthInv : ∀ α β p : ℝ, OInv (Cone (n := n) α β p) :=
  Submission.SphereFlow.PIC2.bw_cone_orthogonal_invariant n hn

lemma stab : ∀ a b p : ℝ → ℝ, Continuous a → Continuous b → Continuous p →
    (∀ s : ℝ, 0 < s → 0 ≤ a s ∧ 0 ≤ b s ∧ 0 ≤ p s ∧ p s < 1) →
    Stab (fun s => Cone (n := n) (a s) (b s) (p s)) :=
  Submission.SphereFlow.PIC2.bw_cone_stability n hn

lemma margin : ∀ K : Set (Ten n), IsCompact K → (∀ R ∈ K, StrictPic R) →
    ∃ μ : ℝ, 0 < μ ∧ ∀ R ∈ K, Pic (R - μ • rnd n) ∧
      ∀ v : Fin n → ℝ, μ * (∑ i, v i * v i) ≤ ∑ i, ∑ j, Ric R i j * v i * v j :=
  Submission.SphereFlow.PIC2.strict_pic2_margin n hn

lemma capture : ∀ μ B : ℝ, 0 < μ → ∃ ε : ℝ, 0 < ε ∧ ∀ α β p : ℝ, 0 ≤ α → α ≤ ε → 0 ≤ β →
    β ≤ ε → 0 ≤ p → p ≤ ε → ∀ R : Ten n, Pic (R - μ • rnd n) →
    (∀ v : Fin n → ℝ, μ * (∑ i, v i * v i) ≤ ∑ i, ∑ j, Ric R i j * v i * v j) →
    Scal R ≤ B → R ∈ Cone (n := n) α β p :=
  Submission.SphereFlow.PIC2.bw_cone_capture n hn

end children

/-! ## Assembly -/

/-- The geometry of one cone `L_{α,β}(D_p)` for `α, β ≥ 0` and `p ≤ 1`. -/
lemma cone_geometry (hn : 4 ≤ n) {α β p : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hp : p ≤ 1) :
    IsClosed (Cone (n := n) α β p) ∧ Convex ℝ (Cone (n := n) α β p) ∧
      OInv (Cone (n := n) α β p) ∧ (∀ R ∈ Cone (n := n) α β p, Alg R) ∧
      (∀ r : ℝ, 0 < r → ∀ R, r • R ∈ Cone (n := n) α β p ↔ R ∈ Cone (n := n) α β p) ∧
      (∀ h : ℝ, 0 ≤ h → ∀ R ∈ Cone (n := n) α β p, R + h • rnd n ∈ Cone (n := n) α β p) := by
  obtain ⟨hcont, hadd, hsmul, -, -, hcomp, hround, halg, hid⟩ := algebra hn
  obtain ⟨hclosed, hcone, hI⟩ := baseCone hn p hp
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hκ : 0 < 1 + 2 * ((n : ℝ) - 1) * α := by
    have := mul_nonneg (mul_nonneg zero_le_two hn1) hα
    linarith
  have hρ : 0 < 1 + ((n : ℝ) - 2) * β := by
    have := mul_nonneg hn2 hβ
    linarith
  -- the inverse deformation
  have e1 : -α / (1 + 2 * ((n : ℝ) - 1) * α) + α +
      2 * ((n : ℝ) - 1) * (-α / (1 + 2 * ((n : ℝ) - 1) * α)) * α = 0 := by
    field_simp
    ring
  have e2 : -β / (1 + ((n : ℝ) - 2) * β) + β +
      ((n : ℝ) - 2) * (-β / (1 + ((n : ℝ) - 2) * β)) * β = 0 := by
    field_simp
    ring
  have e3 : α + -α / (1 + 2 * ((n : ℝ) - 1) * α) +
      2 * ((n : ℝ) - 1) * α * (-α / (1 + 2 * ((n : ℝ) - 1) * α)) = 0 := by
    field_simp
    ring
  have e4 : β + -β / (1 + ((n : ℝ) - 2) * β) +
      ((n : ℝ) - 2) * β * (-β / (1 + ((n : ℝ) - 2) * β)) = 0 := by
    field_simp
    ring
  have hinv1 : ∀ R : Ten n, Deform α β
      (Deform (-α / (1 + 2 * ((n : ℝ) - 1) * α)) (-β / (1 + ((n : ℝ) - 2) * β)) R) = R := by
    intro R
    rw [hcomp, e1, e2, hid]
  have hinv2 : ∀ R : Ten n,
      Deform (-α / (1 + 2 * ((n : ℝ) - 1) * α)) (-β / (1 + ((n : ℝ) - 2) * β))
        (Deform α β R) = R := by
    intro R
    rw [hcomp, e3, e4, hid]
  have hmem : ∀ R : Ten n, R ∈ Cone (n := n) α β p ↔
      Deform (-α / (1 + 2 * ((n : ℝ) - 1) * α)) (-β / (1 + ((n : ℝ) - 2) * β)) R ∈
        Base (n := n) p := by
    intro R
    constructor
    · rintro ⟨S, hS, hSp, rfl⟩
      rw [hinv2]
      exact ⟨hS, hSp⟩
    · intro h
      exact ⟨_, h.1, h.2, (hinv1 R).symm⟩
  have hsm : ∀ S ∈ Base (n := n) p, ∀ x : ℝ, 0 ≤ x → x • S ∈ Base (n := n) p := by
    intro S hS x hx
    simpa using hcone S hS S hS x 0 hx le_rfl
  refine ⟨?_, ?_, orthInv hn α β p, ?_, ?_, ?_⟩
  · have h : Cone (n := n) α β p =
        Deform (-α / (1 + 2 * ((n : ℝ) - 1) * α)) (-β / (1 + ((n : ℝ) - 2) * β)) ⁻¹'
          Base (n := n) p := by
      ext R
      exact hmem R
    rw [h]
    exact hclosed.preimage (hcont _ _)
  · intro x hx y hy a b ha hb hab
    obtain ⟨S, hS, hSp, rfl⟩ := hx
    obtain ⟨T, hT, hTp, rfl⟩ := hy
    obtain ⟨hU, hUp⟩ := hcone S ⟨hS, hSp⟩ T ⟨hT, hTp⟩ a b ha hb
    exact ⟨a • S + b • T, hU, hUp, by rw [hadd, hsmul, hsmul]⟩
  · rintro R ⟨S, hS, -, rfl⟩
    exact halg α β S hS.1
  · intro r hr R
    rw [hmem, hmem, hsmul]
    constructor
    · intro h
      have := hsm _ h r⁻¹ (inv_nonneg.mpr hr.le)
      rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at this
    · intro h
      exact hsm _ h r hr.le
  · intro h hh R hR
    rw [hmem] at hR ⊢
    rw [hadd, hsmul, hround]
    have hc : 0 ≤ h * (1 + 2 * ((n : ℝ) - 1) * (-α / (1 + 2 * ((n : ℝ) - 1) * α))) := by
      apply mul_nonneg hh
      have : 1 + 2 * ((n : ℝ) - 1) * (-α / (1 + 2 * ((n : ℝ) - 1) * α)) =
          1 / (1 + 2 * ((n : ℝ) - 1) * α) := by
        field_simp
        ring
      rw [this]
      positivity
    have := hcone _ hR _ hI 1 _ zero_le_one hc
    rwa [one_smul, ← smul_smul] at this

/-- The explicit parameters are small for some small positive `s`. -/
lemma params_small (hn : 4 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ bwA n s ≤ ε ∧ bwB s ≤ ε ∧ bwP n s ≤ ε := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), bwA n s < ε :=
    (continuous_bwA hn).continuousAt.eventually_lt continuousAt_const (by rw [bwA_zero]; exact hε)
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), bwB s < ε :=
    continuous_bwB.continuousAt.eventually_lt continuousAt_const (by rw [bwB_zero]; exact hε)
  have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), bwP n s < ε :=
    (continuous_bwP hn).continuousAt.eventually_lt continuousAt_const (by rw [bwP_zero]; exact hε)
  have h4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (bwA n s < ε ∧ bwB s < ε ∧ bwP n s < ε) ∧ 0 < s :=
    ((h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨s, ⟨ha, hb, hp⟩, hs⟩ := h4.exists
  exact ⟨s, hs, ha.le, hb.le, hp.le⟩

/-- `o026` through the names above. -/
theorem main (n : ℕ) (hn : 4 ≤ n) :
    ((∀ s : ℝ, 0 < s →
        IsClosed (Cone (n := n) (bwA n s) (bwB s) (bwP n s)) ∧
        Convex ℝ (Cone (n := n) (bwA n s) (bwB s) (bwP n s)) ∧
        OInv (Cone (n := n) (bwA n s) (bwB s) (bwP n s)) ∧
        (∀ R ∈ Cone (n := n) (bwA n s) (bwB s) (bwP n s), Alg R) ∧
        (∀ r : ℝ, 0 < r → ∀ R, r • R ∈ Cone (n := n) (bwA n s) (bwB s) (bwP n s) ↔
          R ∈ Cone (n := n) (bwA n s) (bwB s) (bwP n s)) ∧
        (∀ h : ℝ, 0 ≤ h → ∀ R ∈ Cone (n := n) (bwA n s) (bwB s) (bwP n s),
          R + h • rnd n ∈ Cone (n := n) (bwA n s) (bwB s) (bwP n s))) ∧
      Stab (fun s => Cone (n := n) (bwA n s) (bwB s) (bwP n s))) ∧
    ∀ K : Set (Ten n), IsCompact K → (∀ R ∈ K, StrictPic R) →
      ∃ s : ℝ, 0 < s ∧ K ⊆ Cone (n := n) (bwA n s) (bwB s) (bwP n s) := by
  refine ⟨⟨fun s hs => cone_geometry hn (bwA_pos hn hs).le (bwB_pos hs).le
    (bwP_lt_one hn hs.le).le, ?_⟩, ?_⟩
  · exact stab hn (bwA n) bwB (bwP n) (continuous_bwA hn) continuous_bwB (continuous_bwP hn)
      fun s hs => ⟨(bwA_pos hn hs).le, (bwB_pos hs).le, bwP_nonneg hn hs.le, bwP_lt_one hn hs.le⟩
  · intro K hK hstrict
    obtain ⟨μ, hμ, hmarg⟩ := margin hn K hK hstrict
    have hscal : Continuous (fun R : Ten n => Scal R) := by
      unfold Scal
      fun_prop
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hscal.continuousOn
    obtain ⟨ε, hε, hcap⟩ := capture hn μ B hμ
    obtain ⟨s, hs, ha, hb, hp⟩ := params_small hn hε
    refine ⟨s, hs, fun R hR => ?_⟩
    exact hcap _ _ _ (bwA_pos hn hs).le ha (bwB_pos hs).le hb (bwP_nonneg hn hs.le) hp R
      (hmarg R hR).1 (hmarg R hR).2 ((le_abs_self _).trans (by simpa using hB R hR))

end Submission.Obl.SphereFlow__PIC2__bw_cone_geometry

theorem Submission.SphereFlow.PIC2.bw_cone_geometry : ∀ n : ℕ, 4 ≤ n → (fun (alg : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (round : (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (ric : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ)) => (fun (scal : (Fin n → Fin n → Fin n → Fin n → ℝ) → ℝ) => (fun (action : (Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (orthogonal : (Fin n → Fin n → ℝ) → Prop) => (fun (pic : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (strict : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (oinv : Set (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (geometry : (ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) → Prop) => (fun (stability : (ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) → Prop) => (fun (b : ℝ → ℝ) => (fun (a : ℝ → ℝ) => (fun (p : ℝ → ℝ) => (fun (deform : ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (cones : ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) => (geometry cones ∧ stability cones) ∧ ∀ K : Set (Fin n → Fin n → Fin n → Fin n → ℝ), IsCompact K → (∀ R ∈ K, strict R) → ∃ s : ℝ, 0 < s ∧ K ⊆ cones s) (fun s => {R | ∃ S, pic S ∧ (∀ v : Fin n → ℝ, p s * scal S / (n : ℝ) * (∑ i, v i * v i) ≤ ∑ i, ∑ j, ric S i j * v i * v j) ∧ R = deform s S})) (fun s R i j k l => R i j k l + b s * (ric R i k * (if j = l then 1 else 0) - ric R i l * (if j = k then 1 else 0) - ric R j k * (if i = l then 1 else 0) + ric R j l * (if i = k then 1 else 0)) + (2 * (a s - b s) * scal R / (n : ℝ)) * round i j k l)) (fun s => if s ≤ (1 : ℝ) / 2 then 1 - 1 / (1 + ((n : ℝ) - 2) * s ^ 2) else 1 - 4 / ((n : ℝ) - 2 + 8 * s))) (fun s => if s ≤ (1 : ℝ) / 2 then (2 * s + ((n : ℝ) - 2) * s ^ 2) / (2 * (1 + ((n : ℝ) - 2) * s ^ 2)) else s)) (fun s => if s ≤ (1 : ℝ) / 2 then s else 1 / 2)) (fun C => ∀ α β : ℝ, 0 < α → α ≤ β → ∀ N : ℝ, 0 < N → ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s ∈ Set.Icc α β, ∀ R, R + round ∈ C s → scal R ≤ N → R + (2 : ℝ) • round ∈ C (s + η))) (fun C => ∀ s : ℝ, 0 < s → IsClosed (C s) ∧ Convex ℝ (C s) ∧ oinv (C s) ∧ (∀ R ∈ C s, alg R) ∧ (∀ r : ℝ, 0 < r → ∀ R, r • R ∈ C s ↔ R ∈ C s) ∧ (∀ h : ℝ, 0 ≤ h → ∀ R ∈ C s, R + h • round ∈ C s))) (fun F => ∀ A : (Fin n → Fin n → ℝ), orthogonal A → ∀ R ∈ F, action A R ∈ F)) (fun R => alg R ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 < (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l))) (fun R => alg R ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l))) (fun A => ∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0)) (fun A R i j k l => ∑ a, ∑ b, ∑ c, ∑ d, A i a * A j b * A k c * A l d * R a b c d)) (fun R => ∑ i, ∑ j, R i j i j)) (fun R i j => ∑ k, R i k j k)) (fun i j k l => (if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0))) (fun R => (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) :=
  fun n hn => Submission.Obl.SphereFlow__PIC2__bw_cone_geometry.main n hn
