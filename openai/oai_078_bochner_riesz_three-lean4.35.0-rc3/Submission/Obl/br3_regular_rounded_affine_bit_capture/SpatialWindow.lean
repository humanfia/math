import Mathlib
import Submission.Obl.br3_regular_rounded_affine_bit_capture.SpatialBasic

set_option linter.unusedVariables false

/-!
# One non-full tree level: hit cells grow by at most `4 * 2^(σ m)`

The rounded affine image `y ↦ ⌊μ y / δ⌋ + t + s` is read in the `m`-adic tree of
depth `l`: its level-`j` vertex is the quotient by `2^(m (l - j))`.  When
`|μ| ≈ δ 2^(m l) / 2^p`, a source cell of depth `d ≥ m j - p` meets at most two
level-`j` vertices, and a level-`(j+1)` vertex meets at most two source cells of
depth `d ≤ m (j+1) - p - u` (where `2 / η ≤ 2^u`).  Combined with the bound on the
children of non-full levels this bounds the hit cells across one window.
-/

namespace Submission.Obl.br3_regular_rounded_affine_bit_capture

open Finset
open Submission.Obl.br3_abc_uniform_bad_relations
open Submission.Obl.br3_isotropic_grid_projections

/-- The level-`j` vertex of the translated rounded affine image. -/
noncomputable def treeLabel (μ δ : ℝ) (t s : ℤ) (m l j : ℕ) (y : ℝ) : ℤ :=
  (⌊μ * y / δ⌋ + t + s) / (2 : ℤ) ^ (m * (l - j))

theorem grid_sub_lt {r k : ℕ} {y y' : ℝ} (h : scalarGrid r k y = scalarGrid r k y') :
    (2 : ℝ) ^ (r * k) * y - (2 : ℝ) ^ (r * k) * y' < 1 := by
  unfold scalarGrid at h
  have h1 := Int.floor_le ((2 : ℝ) ^ (r * k) * y')
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ (r * k) * y)
  rw [h] at h2
  linarith

theorem ediv_sub_lt {a a' Q : ℤ} (hQ : 0 < Q) (h : a / Q = a' / Q) : a - a' < Q := by
  have h1 := Int.lt_ediv_add_one_mul_self a hQ
  have h2 := Int.ediv_mul_le a' hQ.ne'
  rw [h, add_mul, one_mul] at h1
  linarith

theorem affine_sub_eq (μ δ y y' : ℝ) (hδ : 0 < δ) :
    |μ * y / δ - μ * y' / δ| = |μ| / δ * |y - y'| := by
  have hrw : μ * y / δ - μ * y' / δ = (μ / δ) * (y - y') := by
    field_simp
  rw [hrw, abs_mul, abs_div, abs_of_pos hδ]

/-- A source cell of depth `r k ≥ m j - p` meets at most two level-`j` vertices. -/
theorem treeLabel_sub_le_of_grid {μ δ : ℝ} (hδ : 0 < δ) (t s : ℤ) {m l j p r k : ℕ}
    (hμ : |μ| ≤ δ * (2 : ℝ) ^ (m * l) / (2 : ℝ) ^ p) (hjl : j ≤ l)
    (hdepth : m * j ≤ p + r * k)
    {y y' : ℝ} (h : scalarGrid r k y = scalarGrid r k y') :
    treeLabel μ δ t s m l j y - treeLabel μ δ t s m l j y' ≤ 1 := by
  set Q : ℤ := (2 : ℤ) ^ (m * (l - j)) with hQ
  have hQpos : 0 < Q := by positivity
  have hQR : (Q : ℝ) = (2 : ℝ) ^ (m * (l - j)) := by simp [hQ]
  have h2pos : (0 : ℝ) < 2 ^ (r * k) := by positivity
  have hyy : |y - y'| < 1 / (2 : ℝ) ^ (r * k) := by
    rw [lt_div_iff₀ h2pos]
    have e1 := grid_sub_lt h
    have e2 := grid_sub_lt h.symm
    have hrw : |y - y'| * (2 : ℝ) ^ (r * k) =
        |(2 : ℝ) ^ (r * k) * y - (2 : ℝ) ^ (r * k) * y'| := by
      rw [← mul_sub, abs_mul, abs_of_pos h2pos, mul_comm]
    rw [hrw, abs_lt]
    constructor <;> linarith
  have hμδ : |μ| / δ ≤ (2 : ℝ) ^ (m * l) / (2 : ℝ) ^ p := by
    rw [div_le_iff₀ hδ]
    calc |μ| ≤ δ * (2 : ℝ) ^ (m * l) / (2 : ℝ) ^ p := hμ
      _ = (2 : ℝ) ^ (m * l) / (2 : ℝ) ^ p * δ := by ring
  have hpow : (2 : ℝ) ^ (m * l) ≤ (2 : ℝ) ^ (m * (l - j)) * ((2 : ℝ) ^ p * (2 : ℝ) ^ (r * k)) := by
    rw [← pow_add, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have : m * (l - j) + m * j = m * l := by rw [← Nat.mul_add, Nat.sub_add_cancel hjl]
    omega
  have hX : |μ * y / δ - μ * y' / δ| < (Q : ℝ) := by
    rw [affine_sub_eq μ δ y y' hδ]
    have hc : (0 : ℝ) < (2 : ℝ) ^ (m * l) / (2 : ℝ) ^ p := by positivity
    calc |μ| / δ * |y - y'| ≤ (2 : ℝ) ^ (m * l) / (2 : ℝ) ^ p * |y - y'| := by gcongr
      _ < (2 : ℝ) ^ (m * l) / (2 : ℝ) ^ p * (1 / (2 : ℝ) ^ (r * k)) := by gcongr
      _ = (2 : ℝ) ^ (m * l) / ((2 : ℝ) ^ p * (2 : ℝ) ^ (r * k)) := by
        field_simp
      _ ≤ (2 : ℝ) ^ (m * (l - j)) := by
        rw [div_le_iff₀ (by positivity)]
        exact hpow
      _ = Q := hQR.symm
  have hfl : ⌊μ * y / δ⌋ - ⌊μ * y' / δ⌋ ≤ Q := by
    have h1 := Int.floor_le (μ * y / δ)
    have h2 := Int.lt_floor_add_one (μ * y' / δ)
    have h3 := (abs_lt.mp hX).2
    have h4 : ((⌊μ * y / δ⌋ - ⌊μ * y' / δ⌋ : ℤ) : ℝ) < (Q : ℝ) + 1 := by
      push_cast
      linarith
    have h5 : ⌊μ * y / δ⌋ - ⌊μ * y' / δ⌋ < Q + 1 := by exact_mod_cast h4
    omega
  unfold treeLabel
  rw [← hQ]
  have hle : ⌊μ * y / δ⌋ + t + s ≤ (⌊μ * y' / δ⌋ + t + s) + 1 * Q := by linarith
  have := Int.ediv_le_ediv hQpos hle
  rw [Int.add_mul_ediv_right _ _ hQpos.ne'] at this
  linarith

/-- A level-`(j+1)` vertex meets at most two source cells of depth
`r k ≤ m (j+1) - p - u`. -/
theorem grid_sub_le_of_treeLabel {μ δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) {u : ℕ}
    (hu : 2 / η ≤ (2 : ℝ) ^ u) (t s : ℤ) {m l j p r k : ℕ}
    (hμ : η * (δ * (2 : ℝ) ^ (m * l)) / (2 : ℝ) ^ (p + 1) ≤ |μ|) (hjl : j + 1 ≤ l)
    (hdepth : r * k + p + u ≤ m * (j + 1))
    {y y' : ℝ} (h : treeLabel μ δ t s m l (j + 1) y = treeLabel μ δ t s m l (j + 1) y') :
    scalarGrid r k y - scalarGrid r k y' ≤ 1 := by
  set Q : ℤ := (2 : ℤ) ^ (m * (l - (j + 1))) with hQ
  have hQpos : 0 < Q := by positivity
  have hQR : (Q : ℝ) = (2 : ℝ) ^ (m * (l - (j + 1))) := by simp [hQ]
  unfold treeLabel at h
  rw [← hQ] at h
  have h1 := ediv_sub_lt hQpos h
  have h2 := ediv_sub_lt hQpos h.symm
  have hX : |μ * y / δ - μ * y' / δ| < (Q : ℝ) := by
    have e1 := Int.floor_le (μ * y / δ)
    have e2 := Int.lt_floor_add_one (μ * y / δ)
    have e3 := Int.floor_le (μ * y' / δ)
    have e4 := Int.lt_floor_add_one (μ * y' / δ)
    have f1 : ⌊μ * y / δ⌋ - ⌊μ * y' / δ⌋ ≤ Q - 1 := by linarith
    have f2 : ⌊μ * y' / δ⌋ - ⌊μ * y / δ⌋ ≤ Q - 1 := by linarith
    have g1 : ((⌊μ * y / δ⌋ : ℤ) : ℝ) - ⌊μ * y' / δ⌋ ≤ (Q : ℝ) - 1 := by exact_mod_cast f1
    have g2 : ((⌊μ * y' / δ⌋ : ℤ) : ℝ) - ⌊μ * y / δ⌋ ≤ (Q : ℝ) - 1 := by exact_mod_cast f2
    rw [abs_lt]
    constructor <;> linarith
  rw [affine_sub_eq μ δ y y' hδ] at hX
  have hμδ : η * (2 : ℝ) ^ (m * l) / (2 : ℝ) ^ (p + 1) ≤ |μ| / δ := by
    rw [le_div_iff₀ hδ]
    calc η * (2 : ℝ) ^ (m * l) / (2 : ℝ) ^ (p + 1) * δ
        = η * (δ * (2 : ℝ) ^ (m * l)) / (2 : ℝ) ^ (p + 1) := by ring
      _ ≤ |μ| := hμ
  set D := |y - y'| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  set E : ℝ := (2 : ℝ) ^ (m * l) with hE
  set F : ℝ := (2 : ℝ) ^ (p + 1) with hF
  set P : ℝ := (2 : ℝ) ^ (r * k) with hP
  set U : ℝ := (2 : ℝ) ^ u with hU
  have hEpos : 0 < E := by positivity
  have hFpos : 0 < F := by positivity
  have hPpos : 0 < P := by positivity
  have hUpos : 0 < U := by positivity
  have hlow : D * (η * E) < (Q : ℝ) * F := by
    have h1 : D * (η * E / F) ≤ |μ| / δ * D := by
      rw [mul_comm (|μ| / δ)]
      exact mul_le_mul_of_nonneg_left hμδ hD0
    have h2 : D * (η * E / F) < Q := lt_of_le_of_lt h1 hX
    have h3 : D * (η * E / F) * F = D * (η * E) := by field_simp
    calc D * (η * E) = D * (η * E / F) * F := h3.symm
      _ < Q * F := by gcongr
  have hηu : 2 ≤ η * U := by
    rw [div_le_iff₀ hη] at hu
    linarith
  have hexp : P * F * (Q : ℝ) * U ≤ 2 * E := by
    rw [hQR, hP, hF, hU, hE]
    have hsum : m * (l - (j + 1)) + m * (j + 1) = m * l := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hjl]
    calc (2 : ℝ) ^ (r * k) * (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (m * (l - (j + 1))) * (2 : ℝ) ^ u
        = (2 : ℝ) ^ (r * k + (p + 1) + m * (l - (j + 1)) + u) := by
          simp only [← pow_add]
      _ ≤ (2 : ℝ) ^ (1 + m * l) := by
          apply pow_le_pow_right₀ (by norm_num)
          omega
      _ = 2 * (2 : ℝ) ^ (m * l) := by rw [pow_add, pow_one]
  have hkey : P * D < 1 := by
    have hpos : 0 < η * E * U := by positivity
    have hchain : P * D * (η * E * U) < 1 * (η * E * U) := by
      calc P * D * (η * E * U) = (D * (η * E)) * (P * U) := by ring
        _ < ((Q : ℝ) * F) * (P * U) := by gcongr
        _ = P * F * (Q : ℝ) * U := by ring
        _ ≤ 2 * E := hexp
        _ ≤ (η * U) * E := by gcongr
        _ = 1 * (η * E * U) := by ring
    exact lt_of_mul_lt_mul_right hchain hpos.le
  have hdiff : P * y - P * y' < 1 := by
    have : P * (y - y') ≤ P * D := by
      gcongr
      exact le_abs_self _
    nlinarith
  unfold scalarGrid
  rw [← hP]
  have e1 := Int.floor_le (P * y)
  have e2 := Int.lt_floor_add_one (P * y')
  have h3 : ((⌊P * y⌋ : ℤ) : ℝ) < ⌊P * y'⌋ + 2 := by linarith
  have h4 : ⌊P * y⌋ < ⌊P * y'⌋ + 2 := by exact_mod_cast h3
  omega

/-- Vertices of a non-full level have few children hit by the mass set. -/
theorem treeLabel_children_le {μ δ σ : ℝ} {t s : ℤ} {m l j : ℕ} (T : Finset ℤ)
    (G : Finset ℝ) (hG : ∀ y ∈ G, ⌊μ * y / δ⌋ + t ∈ T)
    (htree : ∀ z : ℤ, (((T.filter (fun y => (y + s) / (2 : ℤ) ^ (m * (l - j)) = z)).image
        (fun y => (y + s) / (2 : ℤ) ^ (m * (l - (j + 1))))).card : ℝ) ≤ (2 : ℝ) ^ (σ * m))
    (v : ℤ) :
    (((G.filter (fun y => treeLabel μ δ t s m l j y = v)).image
        (treeLabel μ δ t s m l (j + 1))).card : ℝ) ≤ (2 : ℝ) ^ (σ * m) := by
  refine le_trans ?_ (htree v)
  have hsub : (G.filter (fun y => treeLabel μ δ t s m l j y = v)).image
      (treeLabel μ δ t s m l (j + 1)) ⊆
      (T.filter (fun y => (y + s) / (2 : ℤ) ^ (m * (l - j)) = v)).image
        (fun y => (y + s) / (2 : ℤ) ^ (m * (l - (j + 1)))) := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hyG, hyv⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_image.mpr ⟨⌊μ * y / δ⌋ + t, Finset.mem_filter.mpr ⟨hG y hyG, hyv⟩, rfl⟩
  exact_mod_cast Finset.card_le_card hsub

/-- Across one non-full level, the number of hit source cells grows by at most
`4 * 2^(σ m)` from depth `r a` to depth `r b`. -/
theorem window_hit_cells {μ δ η σ : ℝ} (hδ : 0 < δ) (hη : 0 < η) {u : ℕ}
    (hu : 2 / η ≤ (2 : ℝ) ^ u) {t s : ℤ} {m l j p r a b : ℕ}
    (hμlo : η * (δ * (2 : ℝ) ^ (m * l)) / (2 : ℝ) ^ (p + 1) ≤ |μ|)
    (hμhi : |μ| ≤ δ * (2 : ℝ) ^ (m * l) / (2 : ℝ) ^ p)
    (hjl : j + 1 ≤ l) (ha : m * j ≤ p + r * a) (hb : r * b + p + u ≤ m * (j + 1))
    (G : Finset ℝ)
    (htreeG : ∀ v : ℤ, (((G.filter (fun y => treeLabel μ δ t s m l j y = v)).image
        (treeLabel μ δ t s m l (j + 1))).card : ℝ) ≤ (2 : ℝ) ^ (σ * m)) :
    ((G.image (scalarGrid r b)).card : ℝ) ≤
      4 * (2 : ℝ) ^ (σ * m) * (G.image (scalarGrid r a)).card := by
  classical
  have s1 := image_card_le_of_fibers G (scalarGrid r b) (treeLabel μ δ t s m l (j + 1))
    (K := 2) (by
      intro w
      have h := image_card_le_two (G.filter (fun x => treeLabel μ δ t s m l (j + 1) x = w))
        (scalarGrid r b) (by
          intro x hx y hy
          exact grid_sub_le_of_treeLabel hδ hη hu t s hμlo hjl hb
            ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
      exact_mod_cast h)
  have s2 := image_card_le_of_fibers G (treeLabel μ δ t s m l (j + 1))
    (treeLabel μ δ t s m l j) htreeG
  have s3 := image_card_le_of_fibers G (treeLabel μ δ t s m l j) (scalarGrid r a)
    (K := 2) (by
      intro c
      have h := image_card_le_two (G.filter (fun x => scalarGrid r a x = c))
        (treeLabel μ δ t s m l j) (by
          intro x hx y hy
          exact treeLabel_sub_le_of_grid hδ t s hμhi (by omega) ha
            ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
      exact_mod_cast h)
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (σ * m) := by positivity
  calc ((G.image (scalarGrid r b)).card : ℝ)
      ≤ 2 * (G.image (treeLabel μ δ t s m l (j + 1))).card := s1
    _ ≤ 2 * ((2 : ℝ) ^ (σ * m) * (G.image (treeLabel μ δ t s m l j)).card) := by gcongr
    _ ≤ 2 * ((2 : ℝ) ^ (σ * m) * (2 * (G.image (scalarGrid r a)).card)) := by gcongr
    _ = 4 * (2 : ℝ) ^ (σ * m) * (G.image (scalarGrid r a)).card := by ring

end Submission.Obl.br3_regular_rounded_affine_bit_capture
