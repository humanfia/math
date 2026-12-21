/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Support/Broad/PhysicalSupportCount.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Support/Broad/PhysicalSupportCount.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/Broad/PhysicalSupportCount.lean. Existing attributions are retained below.
/- Adapted from this LOT tree, obligation o204, session x0706, branch x0706, commit
   7d685445d6f7737c24b290b9e94f6556b575e750, file Submission/Obl/k4_uniform_sampled_isotropic_branches/PhysicalSupportCount.lean
   (namespace renamed to Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Broad; Native.* read as x0945's adapted Narrowing.*).
   The attributions that file carries are kept below. -/
import Submission.Lib.K4OriginalGeometricReference.GraphCells
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Broad.DescendantProfile
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Narrowing.Path

/-!
# Physical support from actual packets and local graph entries

The three powers of the fine time scale in the packet count cancel the
three powers of the local graph base volume. The remaining source factor
is the original profile increment, with no ambient format-count loss.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Broad.PhysicalGraphCells

open MeasureTheory
open Submission.Lib.K4OriginalGeometricReference.PhysicalGraphCells

noncomputable section

/-- Explicit local predictions on the actual descendants give a finite
physical support. The hypotheses are base boxes and signal oscillation
on each entry, rather than an assumed global support count. -/
theorem actual_packet_graph_cover
    {W : ℕ} {p : Narrowing.PathData W} {Nk L : ℝ} {ω : Fin W → ℝ}
    {ν : Fin W → Measure Line} {E : Fin W → Set Event} {B : Fin W → ℝ}
    {f : ℝ → ℝ} {κ₁ : ℝ} {m : ℕ} {s : ℕ → ℝ} {δ₀ : ℝ}
    {Mp Dp : ℕ} {σ : ℝ}
    (hp : p.Valid Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ) (hNk : 0 < Nk)
    (a : Fin p.C) (n M : ℕ)
    {X : Type*} (Z : X → Fin 3 → ℝ) (signal : X → ℝ)
    (A : Fin p.C → Fin M → Set X) (c : Fin p.C → Fin M → Fin 3 → ℝ)
    {K R mesh : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hmesh : 0 < mesh)
    (hresolve : mesh ≤ K * ((2 : ℝ) ^ p.T (p.lev a) / (2 : ℝ) ^ p.T (p.lev a + n)))
    (hbox : ∀ b, p.lev b = p.lev a + n ∧ p.par^[n] b = a →
      ∀ e x, x ∈ A b e → ∀ j, |Z x j - c b e j| ≤
        K * ((2 : ℝ) ^ p.T (p.lev a) / (2 : ℝ) ^ p.T (p.lev a + n)))
    (hosc : ∀ b, p.lev b = p.lev a + n ∧ p.par^[n] b = a →
      ∀ e x, x ∈ A b e → ∀ y, y ∈ A b e →
        baseCode mesh (Z x) = baseCode mesh (Z y) → |signal x - signal y| ≤ R * mesh) :
    ∃ S : Finset (Fin 4 → ℤ),
      (S.card : ℝ) * mesh ^ 3 ≤
        216 * (M : ℝ) * (2 * R + 2) * K ^ 3 * p.κ ^ 2 *
          Nk ^ ((f (p.r (p.lev a + n)) - f (p.r (p.lev a))) +
            (p.nw (p.lev a + n) - p.nw (p.lev a)) + 2 * (δ₀ * L)) ∧
      ∀ b, p.lev b = p.lev a + n ∧ p.par^[n] b = a →
        ∀ e x, x ∈ A b e → pointCode mesh (Z x) (signal x) ∈ S := by
  classical
  let nodes := Finset.univ.filter fun b : Fin p.C =>
    p.lev b = p.lev a + n ∧ p.par^[n] b = a
  let I : Type := ↥nodes
  have hnode (b : I) : p.lev b.val = p.lev a + n ∧ p.par^[n] b.val = a :=
    (Finset.mem_filter.mp b.property).2
  let H := K * ((2 : ℝ) ^ p.T (p.lev a) / (2 : ℝ) ^ p.T (p.lev a + n))
  choose cells hcells hcover using fun (b : I) (e : Fin M) =>
    graph_cells_volume Z signal (A b.val e) (c b.val e) hR hmesh hresolve
      (hbox b.val (hnode b) e) (hosc b.val (hnode b) e)
  let whole := Finset.univ.biUnion fun be : I × Fin M => cells be.1 be.2
  have hcard : (whole.card : ℝ) ≤ ∑ be : I × Fin M, ((cells be.1 be.2).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hsum : (whole.card : ℝ) * mesh ^ 3 ≤
      (Fintype.card I : ℝ) * (M : ℝ) * (216 * H ^ 3 * (2 * R + 2)) := by
    calc
      _ ≤ (∑ be : I × Fin M, ((cells be.1 be.2).card : ℝ)) * mesh ^ 3 :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ be : I × Fin M, ((cells be.1 be.2).card : ℝ) * mesh ^ 3 :=
        Finset.sum_mul _ _ _
      _ ≤ ∑ _be : I × Fin M, 216 * H ^ 3 * (2 * R + 2) :=
        Finset.sum_le_sum (fun be _ => hcells be.1 be.2)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hraw : path Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ p.r p.T p.nw p.κ
      p.C p.lev p.par p.γ p.j p.c p.u p.Q p.R p.A p.F p.lst := hp
  have hcount : (Fintype.card I : ℝ) ≤ p.κ ^ 2 *
      Nk ^ ((f (p.r (p.lev a + n)) - f (p.r (p.lev a))) +
        (p.nw (p.lev a + n) - p.nw (p.lev a)) + 2 * (δ₀ * L)) *
          ((2 : ℝ) ^ p.T (p.lev a + n) / (2 : ℝ) ^ p.T (p.lev a)) ^ 3 := by
    simpa only [I, Fintype.card_coe, nodes] using path_descendant_count_le hraw hNk a n
  have hcancel : ((2 : ℝ) ^ p.T (p.lev a + n) / (2 : ℝ) ^ p.T (p.lev a)) ^ 3 *
      ((2 : ℝ) ^ p.T (p.lev a) / (2 : ℝ) ^ p.T (p.lev a + n)) ^ 3 = 1 := by
    field_simp
  have hcube : (Fintype.card I : ℝ) *
      ((2 : ℝ) ^ p.T (p.lev a) / (2 : ℝ) ^ p.T (p.lev a + n)) ^ 3 ≤
        p.κ ^ 2 * Nk ^ ((f (p.r (p.lev a + n)) - f (p.r (p.lev a))) +
          (p.nw (p.lev a + n) - p.nw (p.lev a)) + 2 * (δ₀ * L)) := by
    have hh := mul_le_mul_of_nonneg_right hcount
      (show 0 ≤ ((2 : ℝ) ^ p.T (p.lev a) / (2 : ℝ) ^ p.T (p.lev a + n)) ^ 3 by positivity)
    simpa only [mul_assoc, hcancel, mul_one] using hh
  refine ⟨whole, ?_, ?_⟩
  · calc
      _ ≤ (216 * (M : ℝ) * (2 * R + 2) * K ^ 3) *
          ((Fintype.card I : ℝ) *
            ((2 : ℝ) ^ p.T (p.lev a) / (2 : ℝ) ^ p.T (p.lev a + n)) ^ 3) := by
        convert hsum using 1 <;> dsimp only [H] <;> ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left hcube
          (show 0 ≤ 216 * (M : ℝ) * (2 * R + 2) * K ^ 3 by positivity) using 1 <;> ring
  · intro b hb e x hx
    let b' : I := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    exact Finset.mem_biUnion.mpr ⟨(b', e), Finset.mem_univ _, hcover b' e x hx⟩

/-- At the actual relative thickness mesh the preceding construction has
support exponent `3 + d₁`, up to the six frozen profile/width errors. -/
theorem actual_packet_graph_support_dimension
    {W : ℕ} {p : Narrowing.PathData W} {Nk L : ℝ} {ω : Fin W → ℝ}
    {ν : Fin W → Measure Line} {E : Fin W → Set Event} {B : Fin W → ℝ}
    {f : ℝ → ℝ} {κ₁ : ℝ} {m : ℕ} {s : ℕ → ℝ} {δ₀ : ℝ}
    {Mp Dp : ℕ} {σ : ℝ}
    (hp : p.Valid Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ) (hNk : 1 ≤ Nk)
    (a : Fin p.C) (n M : ℕ) (hn : p.lev a + n < m) {d₁ f₀ : ℝ}
    (hold : |f (p.r (p.lev a)) - f₀ - d₁ * p.r (p.lev a)| ≤ δ₀ * L)
    (hfine : |f (p.r (p.lev a + n)) - f₀ - d₁ * p.r (p.lev a + n)| ≤ δ₀ * L)
    {X : Type*} (Z : X → Fin 3 → ℝ) (signal : X → ℝ)
    (A : Fin p.C → Fin M → Set X) (c : Fin p.C → Fin M → Fin 3 → ℝ)
    {K R mesh : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hmesh : 0 < mesh)
    (hmeshN : mesh = Nk ^ (-(p.r (p.lev a + n) - p.r (p.lev a))))
    (hresolve : mesh ≤ K * ((2 : ℝ) ^ p.T (p.lev a) / (2 : ℝ) ^ p.T (p.lev a + n)))
    (hbox : ∀ b, p.lev b = p.lev a + n ∧ p.par^[n] b = a →
      ∀ e x, x ∈ A b e → ∀ j, |Z x j - c b e j| ≤
        K * ((2 : ℝ) ^ p.T (p.lev a) / (2 : ℝ) ^ p.T (p.lev a + n)))
    (hosc : ∀ b, p.lev b = p.lev a + n ∧ p.par^[n] b = a →
      ∀ e x, x ∈ A b e → ∀ y, y ∈ A b e →
        baseCode mesh (Z x) = baseCode mesh (Z y) → |signal x - signal y| ≤ R * mesh) :
    ∃ S : Finset (Fin 4 → ℤ),
      (S.card : ℝ) * mesh ^ (3 + d₁) ≤
        216 * (M : ℝ) * (2 * R + 2) * K ^ 3 * p.κ ^ 2 * Nk ^ (6 * (δ₀ * L)) ∧
      ∀ b, p.lev b = p.lev a + n ∧ p.par^[n] b = a →
        ∀ e x, x ∈ A b e → pointCode mesh (Z x) (signal x) ∈ S := by
  have hNpos : 0 < Nk := zero_lt_one.trans_le hNk
  obtain ⟨S, hS, hcover⟩ := actual_packet_graph_cover hp hNpos a n M Z signal A c
    hK hR hmesh hresolve hbox hosc
  have ha : p.lev a < m := by omega
  obtain ⟨_, _, _, _, hwa, _⟩ := hp.2.2.2.2.1 (p.lev a) ha
  obtain ⟨_, _, _, _, hwn, _⟩ := hp.2.2.2.2.1 (p.lev a + n) hn
  simp only [zero_mul, sub_zero] at hwa hwn
  have hexp : (f (p.r (p.lev a + n)) - f (p.r (p.lev a))) +
      (p.nw (p.lev a + n) - p.nw (p.lev a)) + 2 * (δ₀ * L) +
        (-d₁ * (p.r (p.lev a + n) - p.r (p.lev a))) ≤ 6 * (δ₀ * L) := by
    rcases abs_le.mp hold with ⟨h₀, h₁⟩
    rcases abs_le.mp hfine with ⟨h₂, h₃⟩
    rcases abs_le.mp hwa with ⟨h₄, h₅⟩
    rcases abs_le.mp hwn with ⟨h₆, h₇⟩
    nlinarith
  have hpow : mesh ^ d₁ = Nk ^ (-d₁ * (p.r (p.lev a + n) - p.r (p.lev a))) := by
    rw [hmeshN, ← Real.rpow_mul hNpos.le]
    congr 1
    ring
  have hsplit : mesh ^ (3 + d₁) = mesh ^ 3 * mesh ^ d₁ := by
    rw [Real.rpow_add hmesh]
    norm_num
  refine ⟨S, ?_, hcover⟩
  calc
    (S.card : ℝ) * mesh ^ (3 + d₁) = ((S.card : ℝ) * mesh ^ 3) * mesh ^ d₁ := by
      rw [hsplit, mul_assoc]
    _ ≤ (216 * (M : ℝ) * (2 * R + 2) * K ^ 3 * p.κ ^ 2 *
        Nk ^ ((f (p.r (p.lev a + n)) - f (p.r (p.lev a))) +
          (p.nw (p.lev a + n) - p.nw (p.lev a)) + 2 * (δ₀ * L))) * mesh ^ d₁ :=
      mul_le_mul_of_nonneg_right hS (Real.rpow_nonneg hmesh.le _)
    _ ≤ _ := by
      rw [hpow, mul_assoc, ← Real.rpow_add hNpos]
      gcongr

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Broad.PhysicalGraphCells
