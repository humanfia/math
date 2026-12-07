import Mathlib
import Submission.Lib.BR3Incidence

/-!
# Coarse transfer for exactly regular incidence configurations

`Cfg ρ η s d P m T` is the configuration predicate `C` of the frozen statement
(with `u x i = x i`).  For a grid map `g x i = ⌊M * x i⌋`:

* `card_image_mul_le_card_biUnion`: if every occupied `g`-cell of every attached
  family holds exactly `μ` elements, the union has at least `μ` elements per
  occupied cell of the union (no regularization of the union is needed).
* `coarse_transfer`: one representative point per occupied point cell of one
  residue class modulo `8`, and one global representative line per occupied
  line cell (again one residue class per family, pruned to a common size),
  form a configuration `Cfg` at scale `6 / M`, whose union is controlled by the
  original union.
-/

namespace Submission.Lib.BR3CoarseKaufman

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (Plane)

/-- The configuration predicate `C` of the frozen statement, with `u x i = x i`. -/
def Cfg (ρ η s d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane) : Prop :=
  P.Nonempty ∧ (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧ (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧
  (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
    ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card) ∧
  0 < m ∧ (∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
    (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
    (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * (T x).card) ∧
    (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ))

/-- G1: the union has at least `μ` elements over each of its occupied cells. -/
theorem card_image_mul_le_card_biUnion {X Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    (P : Finset X) (T : X → Finset Y) (g : Y → Z) (μ : ℕ)
    (hμ : ∀ x ∈ P, ∀ l ∈ T x, ((T x).filter (fun z => g z = g l)).card = μ) :
    ((P.biUnion T).image g).card * μ ≤ (P.biUnion T).card := by
  classical
  rw [card_eq_sum_card_image g (P.biUnion T), ← smul_eq_mul]
  apply card_nsmul_le_sum
  intro c hc
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hc
  obtain ⟨x, hx, hlx⟩ := mem_biUnion.mp hl
  rw [← hμ x hx l hlx]
  apply card_le_card
  intro z hz
  obtain ⟨hzT, hzg⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, hx, hzT⟩, hzg⟩


/-! ### Grid cells -/

/-- Two points in one cell of `x ↦ ⌊M * x⌋` are close in each coordinate. -/
theorem coord_close_of_floor_eq {M : ℝ} (hM : 0 < M) {g : Plane → Fin 2 → ℤ}
    (hg : ∀ x i, g x i = ⌊M * x i⌋) {x y : Plane} (hxy : g x = g y) (i : Fin 2) :
    |x i - y i| < 1 / M := by
  have h := congrFun hxy i
  rw [hg, hg] at h
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← mul_sub, abs_mul, abs_of_pos hM] at h1
  rw [lt_div_iff₀ hM]
  linarith

theorem dist_lt_of_floor_eq {M : ℝ} (hM : 0 < M) {g : Plane → Fin 2 → ℤ}
    (hg : ∀ x i, g x i = ⌊M * x i⌋) {x y : Plane} (hxy : g x = g y) :
    dist x y < 2 / M := by
  have h0 := coord_close_of_floor_eq hM hg hxy 0
  have h1 := coord_close_of_floor_eq hM hg hxy 1
  have := Submission.Lib.BR3Incidence.plane_dist_le x y
  have h2 : 2 / M = 1 / M + 1 / M := by ring
  linarith

/-- Residues of a cell modulo `8`. -/
def res (c : Fin 2 → ℤ) : Fin 2 → ℤ := fun i => c i % 8

/-- The `64` residue classes. -/
def residues : Finset (Fin 2 → ℤ) := Fintype.piFinset (fun _ => Finset.Ico (0 : ℤ) 8)

theorem res_mem (c : Fin 2 → ℤ) : res c ∈ residues := by
  simp only [residues, Fintype.mem_piFinset, Finset.mem_Ico, res]
  intro i
  exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩

theorem card_residues : residues.card = 64 := by
  simp [residues, Fintype.card_piFinset]

theorem abs_coord_le_dist (x y : Plane) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  have hsq := Submission.Lib.BR3Incidence.plane_dist_sq x y
  have h0 : |x 0 - y 0| ≤ dist x y := by
    apply abs_le_of_sq_le_sq' _ dist_nonneg |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)
    nlinarith [sq_nonneg (x 1 - y 1)]
  have h1 : |x 1 - y 1| ≤ dist x y := by
    apply abs_le_of_sq_le_sq' _ dist_nonneg |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)
    nlinarith [sq_nonneg (x 0 - y 0)]
  fin_cases i
  · exact h0
  · exact h1

/-- Distinct cells of one residue class are more than `7 / M` apart. -/
theorem seven_lt_dist {M : ℝ} (hM : 0 < M) {g : Plane → Fin 2 → ℤ}
    (hg : ∀ x i, g x i = ⌊M * x i⌋) {x y : Plane} (hne : g x ≠ g y)
    (hres : res (g x) = res (g y)) : 7 / M < dist x y := by
  obtain ⟨i, hi⟩ : ∃ i, g x i ≠ g y i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hr : g x i % 8 = g y i % 8 := congrFun hres i
  have hdvd : (8 : ℤ) ∣ g x i - g y i := Int.ModEq.dvd hr.symm
  have hfar : 8 ≤ |g x i - g y i| := by
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hi
      linarith
    rw [hk, abs_mul]
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    norm_num
    linarith
  have ha1 := Int.floor_le (M * x i)
  have ha2 := Int.lt_floor_add_one (M * x i)
  have hb1 := Int.floor_le (M * y i)
  have hb2 := Int.lt_floor_add_one (M * y i)
  rw [hg, hg] at hfar
  have hfar' : (8 : ℝ) ≤ |((⌊M * x i⌋ : ℤ) : ℝ) - ((⌊M * y i⌋ : ℤ) : ℝ)| := by
    exact_mod_cast hfar
  have hq : 7 < |M * x i - M * y i| := by
    rcases le_abs'.mp hfar' with hc | hc
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
  rw [← mul_sub, abs_mul, abs_of_pos hM] at hq
  have h7 : 7 / M < |x i - y i| := by
    rw [div_lt_iff₀ hM]
    linarith
  exact h7.trans_le (abs_coord_le_dist x y i)

/-- A fiber of a map into a finite set of classes holds a `1 / #classes` share. -/
theorem exists_large_fiber {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (hf : ∀ a ∈ s, f a ∈ t) (ht : t.Nonempty) :
    ∃ y ∈ t, s.card ≤ t.card * (s.filter (fun a => f a = y)).card := by
  classical
  by_contra h
  push Not at h
  have hsum := card_eq_sum_card_fiberwise hf
  have hlt : ∑ y ∈ t, t.card * (s.filter (fun a => f a = y)).card < ∑ y ∈ t, s.card :=
    sum_lt_sum_of_nonempty ht h
  rw [← mul_sum, sum_const, smul_eq_mul, ← hsum] at hlt
  exact lt_irrefl _ hlt

/-- A chosen element of a finite set in a given cell. -/
noncomputable def rep (V : Finset Plane) (g : Plane → Fin 2 → ℤ) (c : Fin 2 → ℤ) : Plane := by
  classical
  exact if hc : ∃ x ∈ V, g x = c then hc.choose else 0

theorem rep_spec {V : Finset Plane} {g : Plane → Fin 2 → ℤ} {c : Fin 2 → ℤ}
    (hc : c ∈ V.image g) : rep V g c ∈ V ∧ g (rep V g c) = c := by
  classical
  have hex : ∃ x ∈ V, g x = c := by
    obtain ⟨x, hx, hxc⟩ := mem_image.mp hc
    exact ⟨x, hx, hxc⟩
  have h1 : rep V g c = hex.choose := by simp [rep, hex]
  rw [h1]
  exact hex.choose_spec

theorem card_image_rep {V : Finset Plane} {g : Plane → Fin 2 → ℤ} {C : Finset (Fin 2 → ℤ)}
    (hC : C ⊆ V.image g) : (C.image (rep V g)).card = C.card := by
  apply card_image_of_injOn
  intro c hc c' hc' h
  have h1 := (rep_spec (hC hc)).2
  have h2 := (rep_spec (hC hc')).2
  rw [← h1, ← h2]
  exact congrArg g h


/-! ### The coarse configuration -/

theorem two_rpow_le_two {s : ℝ} (hs1 : s ≤ 1) : (2 : ℝ) ^ s ≤ 2 := by
  calc (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
    _ = 2 := by norm_num

/-- **Coarse transfer.** From an attached family with a common cell population `μ`,
representatives of the occupied cells of side `1 / M` (one residue class modulo `8`
for points, one per family for lines, pruned to a common size `m'`, lines chosen
once globally) form a configuration `Cfg` at scale `6 / M`.  Its union is at most
the number of occupied line cells of the original union, so `μ` times it is at
most the original union; and `m ≤ 64 m' μ`.  The ball-count hypotheses are about
occupied cells of the original sets. -/
theorem coarse_transfer {ρ η' s d M A : ℝ} {P : Finset Plane} {m μ : ℕ}
    {T : Plane → Finset Plane} {g : Plane → Fin 2 → ℤ}
    (hM : 0 < M) (hg : ∀ x i, g x i = ⌊M * x i⌋)
    (hPne : P.Nonempty) (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ))
    (hμ : ∀ x ∈ P, ∀ l ∈ T x, ((T x).filter (fun z => g z = g l)).card = μ)
    (hρ : ρ ≤ 4 / M) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hA0 : 0 ≤ A)
    (hA : 128 * A ≤ (6 / M) ^ (-η'))
    (hPball : ∀ (z : Plane) (r : ℝ), 6 / M ≤ r → r ≤ 1 →
      (((P.image g).filter (fun c => ∃ x ∈ P, g x = c ∧ dist x z ≤ r)).card : ℝ) ≤
        A * r ^ d * (P.image g).card)
    (hTball : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), 6 / M ≤ r → r ≤ 2 →
      ((((T x).image g).filter (fun c => ∃ l ∈ T x, g l = c ∧ dist l z ≤ r)).card : ℝ) ≤
        A * r ^ s * ((T x).image g).card) :
    ∃ (P' : Finset Plane) (m' : ℕ) (T' : Plane → Finset Plane),
      Cfg (6 / M) η' s d P' m' T' ∧ (P'.biUnion T').card * μ ≤ (P.biUnion T).card ∧
        m ≤ 64 * m' * μ ∧ (P'.biUnion T').card ≤ ((P.biUnion T).image g).card ∧
        ∀ x ∈ P, ((T x).image g).card ≤ 64 * m' := by
  classical
  set L := P.biUnion T with hL
  have hLbox : ∀ l ∈ L, |l 0| ≤ 1 ∧ |l 1| ≤ 1 := by
    intro l hl
    obtain ⟨x, hx, hlx⟩ := mem_biUnion.mp hl
    exact (hT x hx).2.1 l hlx
  -- every family has the same number `F` of occupied cells
  have hF : ∀ x ∈ P, ((T x).image g).card * μ = m := by
    intro x hx
    rw [← (hT x hx).1, card_eq_sum_card_image g (T x), ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro c hc
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hc
    exact (hμ x hx l hl).symm
  obtain ⟨x₀, hx₀⟩ := hPne
  set F := ((T x₀).image g).card with hFdef
  have hμpos : 0 < μ := by
    by_contra h0
    push Not at h0
    have h2 := hF x₀ hx₀
    have : μ = 0 := by omega
    rw [this, mul_zero] at h2
    omega
  have hFx : ∀ x ∈ P, ((T x).image g).card = F :=
    fun x hx => Nat.eq_of_mul_eq_mul_right hμpos ((hF x hx).trans (hF x₀ hx₀).symm)
  have hFpos : 0 < F := by
    rw [hFdef]
    apply card_pos.mpr
    have hne : (T x₀).Nonempty := by
      apply card_pos.mp
      rw [(hT x₀ hx₀).1]
      exact hm
    exact hne.image g
  -- points: one residue class of occupied cells
  obtain ⟨ρP, -, hρP⟩ := exists_large_fiber (P.image g) residues res
    (fun c _ => res_mem c) ⟨res 0, res_mem 0⟩
  rw [card_residues] at hρP
  set Cp := (P.image g).filter (fun c => res c = ρP) with hCp
  set P' := Cp.image (rep P g) with hP'
  have hCpsub : Cp ⊆ P.image g := filter_subset _ _
  have hP'card : P'.card = Cp.card := card_image_rep hCpsub
  have hP'P : P' ⊆ P := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
    exact (rep_spec (hCpsub hc)).1
  have hP'res : ∀ x ∈ P', res (g x) = ρP := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
    rw [(rep_spec (hCpsub hc)).2]
    exact (mem_filter.mp hc).2
  have hPimpos : 0 < (P.image g).card := card_pos.mpr ⟨g x₀, mem_image_of_mem g hx₀⟩
  -- lines: in each family one residue class, pruned to a common size
  set m' := (F + 63) / 64 with hm'
  have hm'pos : 0 < m' := by omega
  have hsel : ∀ x, ∃ S : Finset (Fin 2 → ℤ), x ∈ P → S ⊆ (T x).image g ∧ S.card = m' ∧
      ∀ c ∈ S, ∀ c' ∈ S, res c = res c' := by
    intro x
    by_cases hx : x ∈ P
    · obtain ⟨ρx, -, hρx⟩ := exists_large_fiber ((T x).image g) residues res
        (fun c _ => res_mem c) ⟨res 0, res_mem 0⟩
      rw [card_residues, hFx x hx] at hρx
      have hle : m' ≤ (((T x).image g).filter (fun c => res c = ρx)).card := by omega
      obtain ⟨S, hS, hScard⟩ := exists_subset_card_eq hle
      refine ⟨S, fun _ => ⟨hS.trans (filter_subset _ _), hScard, ?_⟩⟩
      intro c hc c' hc'
      rw [(mem_filter.mp (hS hc)).2, (mem_filter.mp (hS hc')).2]
    · exact ⟨∅, fun h => absurd h hx⟩
  choose S hS using hsel
  set T' : Plane → Finset Plane := fun x => (S x).image (rep L g) with hT'
  have hSL : ∀ x ∈ P, S x ⊆ L.image g := by
    intro x hx c hc
    obtain ⟨l, hl, rfl⟩ := mem_image.mp ((hS x hx).1 hc)
    exact mem_image_of_mem g (mem_biUnion.mpr ⟨x, hx, hl⟩)
  have hT'card : ∀ x ∈ P, (T' x).card = m' := by
    intro x hx
    rw [hT', card_image_rep (hSL x hx)]
    exact (hS x hx).2.1
  -- a representative line is close to an attached line in its cell
  have hT'near : ∀ x ∈ P, ∀ ℓ ∈ T' x, ∃ l ∈ T x, g l = g ℓ ∧ ℓ ∈ L := by
    intro x hx ℓ hℓ
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hℓ
    obtain ⟨l, hl, hlc⟩ := mem_image.mp ((hS x hx).1 hc)
    have hr := rep_spec (hSL x hx hc)
    exact ⟨l, hl, hlc.trans hr.2.symm, hr.1⟩
  have hFle : (F : ℝ) ≤ 64 * m' := by
    have : F ≤ 64 * m' := by omega
    exact_mod_cast this
  have h2M : 2 / M ≤ 6 / M := div_le_div_of_nonneg_right (by norm_num) hM.le
  have hcoarse : (P'.biUnion T').card ≤ (L.image g).card := by
    have hsub : P'.biUnion T' ⊆ (L.image g).image (rep L g) := by
      intro ℓ hℓ
      obtain ⟨x, hx, hℓx⟩ := mem_biUnion.mp hℓ
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hℓx
      exact mem_image_of_mem _ (hSL x (hP'P hx) hc)
    have := card_le_card hsub
    rwa [card_image_rep (subset_refl _)] at this
  refine ⟨P', m', T', ⟨?_, ?_, ?_, ?_, hm'pos, ?_⟩, ?_, ?_, hcoarse, ?_⟩
  · -- nonempty
    apply card_pos.mp
    rw [hP'card]
    omega
  · intro x hx
    exact hPbox x (hP'P hx)
  · -- separation
    intro x hx y hy hxy
    have hgxy : g x ≠ g y := by
      intro he
      apply hxy
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
      obtain ⟨c', hc', rfl⟩ := mem_image.mp hy
      rw [(rep_spec (hCpsub hc)).2, (rep_spec (hCpsub hc')).2] at he
      rw [he]
    have := seven_lt_dist hM hg hgxy ((hP'res x hx).trans (hP'res y hy).symm)
    have h76 : 6 / M ≤ 7 / M := div_le_div_of_nonneg_right (by norm_num) hM.le
    linarith
  · -- point ball counts
    intro z r hr hr1
    have hsub : ((P'.filter (fun x => dist x z ≤ r)).image g) ⊆
        (P.image g).filter (fun c => ∃ x ∈ P, g x = c ∧ dist x z ≤ r) := by
      intro c hc
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
      obtain ⟨hxP', hxz⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_image_of_mem g (hP'P hxP'), x, hP'P hxP', rfl, hxz⟩
    have hinj : ((P'.filter (fun x => dist x z ≤ r)).image g).card =
        (P'.filter (fun x => dist x z ≤ r)).card := by
      apply card_image_of_injOn
      intro x hx y hy he
      obtain ⟨c, hc, rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      obtain ⟨c', hc', rfl⟩ := mem_image.mp (mem_filter.mp hy).1
      have he' : c = c' := by
        rw [← (rep_spec (hCpsub hc)).2, ← (rep_spec (hCpsub hc')).2]
        exact he
      rw [he']
    have hcount := hPball z r hr hr1
    have hr0 : 0 ≤ r := le_trans (by positivity) hr
    have hrd : 0 ≤ r ^ d := Real.rpow_nonneg hr0 d
    have hP64 : ((P.image g).card : ℝ) ≤ 64 * P'.card := by
      rw [hP'card]
      exact_mod_cast hρP
    calc ((P'.filter (fun x => dist x z ≤ r)).card : ℝ)
        = (((P'.filter (fun x => dist x z ≤ r)).image g).card : ℝ) := by rw [hinj]
      _ ≤ (((P.image g).filter (fun c => ∃ x ∈ P, g x = c ∧ dist x z ≤ r)).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ A * r ^ d * (P.image g).card := hcount
      _ ≤ A * r ^ d * (64 * P'.card) := by
          apply mul_le_mul_of_nonneg_left hP64 (mul_nonneg hA0 hrd)
      _ = (64 * A) * r ^ d * P'.card := by ring
      _ ≤ (6 / M) ^ (-η') * r ^ d * P'.card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          apply mul_le_mul_of_nonneg_right _ hrd
          linarith
  · -- the families
    intro x hx
    have hxP := hP'P hx
    refine ⟨hT'card x hxP, ?_, ?_, ?_, ?_⟩
    · intro ℓ hℓ
      obtain ⟨l, -, -, hℓL⟩ := hT'near x hxP ℓ hℓ
      exact hLbox ℓ hℓL
    · -- separation within a family
      intro ℓ hℓ ℓ' hℓ' hne
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hℓ
      obtain ⟨c', hc', rfl⟩ := mem_image.mp hℓ'
      have h1 := (rep_spec (hSL x hxP hc)).2
      have h2 := (rep_spec (hSL x hxP hc')).2
      have hgne : g (rep L g c) ≠ g (rep L g c') := by
        rw [h1, h2]
        intro he
        apply hne
        rw [he]
      have hres : res (g (rep L g c)) = res (g (rep L g c')) := by
        rw [h1, h2]
        exact (hS x hxP).2.2 c hc c' hc'
      have := seven_lt_dist hM hg hgne hres
      have h76 : 6 / M ≤ 7 / M := div_le_div_of_nonneg_right (by norm_num) hM.le
      linarith
    · -- line ball counts
      intro z r hr hr1
      have hr0 : 0 ≤ r := le_trans (by positivity) hr
      have h2r : 2 / M ≤ r := h2M.trans hr
      have hsub : (((T' x).filter (fun ℓ => dist ℓ z ≤ r)).image g) ⊆
          ((T x).image g).filter (fun c => ∃ l ∈ T x, g l = c ∧ dist l z ≤ r + 2 / M) := by
        intro c hc
        obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hc
        obtain ⟨hℓT, hℓz⟩ := mem_filter.mp hℓ
        obtain ⟨l, hl, hlg, -⟩ := hT'near x hxP ℓ hℓT
        refine mem_filter.mpr ⟨?_, l, hl, hlg, ?_⟩
        · rw [← hlg]
          exact mem_image_of_mem g hl
        · have hd := dist_lt_of_floor_eq hM hg hlg
          have := dist_triangle l ℓ z
          linarith
      have hinj : (((T' x).filter (fun ℓ => dist ℓ z ≤ r)).image g).card =
          ((T' x).filter (fun ℓ => dist ℓ z ≤ r)).card := by
        apply card_image_of_injOn
        intro ℓ hℓ ℓ' hℓ' he
        obtain ⟨c, hc, rfl⟩ := mem_image.mp (mem_filter.mp hℓ).1
        obtain ⟨c', hc', rfl⟩ := mem_image.mp (mem_filter.mp hℓ').1
        have he' : c = c' := by
          rw [← (rep_spec (hSL x hxP hc)).2, ← (rep_spec (hSL x hxP hc')).2]
          exact he
        rw [he']
      have h2M0 : 0 ≤ 2 / M := by positivity
      have hcount := hTball x hxP z (r + 2 / M) (by linarith)
        (by
          have : 2 / M ≤ 1 := by
            have h6 : 6 / M ≤ 1 := hr.trans hr1
            have : 2 / M = (6 / M) / 3 := by ring
            linarith
          linarith)
      rw [hFx x hxP] at hcount
      have hpow : (r + 2 / M) ^ s ≤ 2 * r ^ s := by
        calc (r + 2 / M) ^ s ≤ (2 * r) ^ s :=
              Real.rpow_le_rpow (by positivity) (by linarith) hs0
          _ = 2 ^ s * r ^ s := Real.mul_rpow (by norm_num) hr0
          _ ≤ 2 * r ^ s := mul_le_mul_of_nonneg_right (two_rpow_le_two hs1)
              (Real.rpow_nonneg hr0 s)
      have hrs : 0 ≤ r ^ s := Real.rpow_nonneg hr0 s
      rw [hT'card x hxP]
      calc (((T' x).filter (fun ℓ => dist ℓ z ≤ r)).card : ℝ)
          = ((((T' x).filter (fun ℓ => dist ℓ z ≤ r)).image g).card : ℝ) := by rw [hinj]
        _ ≤ ((((T x).image g).filter
              (fun c => ∃ l ∈ T x, g l = c ∧ dist l z ≤ r + 2 / M)).card : ℝ) := by
            exact_mod_cast card_le_card hsub
        _ ≤ A * (r + 2 / M) ^ s * F := hcount
        _ ≤ A * (2 * r ^ s) * (64 * m') := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hA0) hFle
              (Nat.cast_nonneg _) (mul_nonneg hA0 (by positivity))
        _ = (128 * A) * r ^ s * m' := by ring
        _ ≤ (6 / M) ^ (-η') * r ^ s * m' := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_right hA hrs
    · -- incidence
      intro ℓ hℓ
      obtain ⟨l, hl, hlg, -⟩ := hT'near x hxP ℓ hℓ
      have hinc := (hT x hxP).2.2 l hl
      have h0 := coord_close_of_floor_eq hM hg hlg 0
      have h1 := coord_close_of_floor_eq hM hg hlg 1
      have hx0 := (hPbox x hxP).1
      have heq : x 1 - ℓ 0 * x 0 - ℓ 1 =
          (x 1 - l 0 * x 0 - l 1) + (l 0 - ℓ 0) * x 0 + (l 1 - ℓ 1) := by ring
      rw [heq]
      have hprod : |(l 0 - ℓ 0) * x 0| ≤ 1 / M := by
        rw [abs_mul]
        calc |l 0 - ℓ 0| * |x 0| ≤ |l 0 - ℓ 0| * 1 :=
              mul_le_mul_of_nonneg_left hx0 (abs_nonneg _)
          _ ≤ 1 / M := by linarith
      have ha := abs_add_le ((x 1 - l 0 * x 0 - l 1) + (l 0 - ℓ 0) * x 0) (l 1 - ℓ 1)
      have hb := abs_add_le (x 1 - l 0 * x 0 - l 1) ((l 0 - ℓ 0) * x 0)
      have h6 : 6 / M = 4 / M + 1 / M + 1 / M := by ring
      linarith
  · -- the coarse union is controlled by the occupied line cells
    have hsub : P'.biUnion T' ⊆ (L.image g).image (rep L g) := by
      intro ℓ hℓ
      obtain ⟨x, hx, hℓx⟩ := mem_biUnion.mp hℓ
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hℓx
      exact mem_image_of_mem _ (hSL x (hP'P hx) hc)
    have h1 : (P'.biUnion T').card ≤ (L.image g).card := by
      have := card_le_card hsub
      rwa [card_image_rep (subset_refl _)] at this
    have h2 := card_image_mul_le_card_biUnion P T g μ hμ
    calc (P'.biUnion T').card * μ ≤ (L.image g).card * μ := Nat.mul_le_mul_right μ h1
      _ ≤ L.card := h2
  · -- the family size
    have := hF x₀ hx₀
    rw [← hFdef] at this
    have hF64 : F ≤ 64 * m' := by omega
    calc m = F * μ := this.symm
      _ ≤ 64 * m' * μ := Nat.mul_le_mul_right μ hF64
  · intro x hx
    rw [hFx x hx]
    omega


/-! ### Ball counts of occupied cells -/

/-- A fiber of a uniform map has at most the common population. -/
theorem fiber_card_le {S : Finset Plane} {g : Plane → Fin 2 → ℤ} {π : ℕ}
    (hπ : ∀ x ∈ S, (S.filter (fun y => g y = g x)).card = π) (c : Fin 2 → ℤ) :
    (S.filter (fun y => g y = c)).card ≤ π := by
  classical
  by_cases h : ∃ x ∈ S, g x = c
  · obtain ⟨x, hx, rfl⟩ := h
    exact (hπ x hx).le
  · push Not at h
    have : S.filter (fun y => g y = c) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro y hy
      exact h y hy
    rw [this, card_empty]
    exact Nat.zero_le _

/-- The points of a union of occupied cells: `#cells * π`. -/
theorem card_filter_mem_cells {S : Finset Plane} {g : Plane → Fin 2 → ℤ} {π : ℕ}
    (hπ : ∀ x ∈ S, (S.filter (fun y => g y = g x)).card = π)
    (C : Finset (Fin 2 → ℤ)) (hC : C ⊆ S.image g) :
    (S.filter (fun y => g y ∈ C)).card = C.card * π := by
  classical
  rw [card_eq_sum_card_fiberwise (s := S.filter (fun y => g y ∈ C)) (f := g) (t := C)
    (by intro y hy; exact (mem_filter.mp hy).2)]
  rw [← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro c hc
  obtain ⟨x, hx, rfl⟩ := mem_image.mp (hC hc)
  rw [← hπ x hx]
  congr 1
  ext y
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hy, -⟩, he⟩
    exact ⟨hy, he⟩
  · rintro ⟨hy, he⟩
    exact ⟨⟨hy, he ▸ hc⟩, he⟩

/-- Points of a set of cells: at most `#cells * π`. -/
theorem card_filter_mem_le {S : Finset Plane} {g : Plane → Fin 2 → ℤ} {π : ℕ}
    (hπ : ∀ x ∈ S, (S.filter (fun y => g y = g x)).card = π)
    (C : Finset (Fin 2 → ℤ)) :
    (S.filter (fun y => g y ∈ C)).card ≤ C.card * π := by
  classical
  rw [card_eq_sum_card_fiberwise (s := S.filter (fun y => g y ∈ C)) (f := g) (t := C)
    (by intro y hy; exact (mem_filter.mp hy).2)]
  calc ∑ c ∈ C, ((S.filter (fun y => g y ∈ C)).filter (fun y => g y = c)).card
      ≤ ∑ c ∈ C, π := by
        apply sum_le_sum
        intro c _
        calc ((S.filter (fun y => g y ∈ C)).filter (fun y => g y = c)).card
            ≤ (S.filter (fun y => g y = c)).card := by
              apply card_le_card
              intro y hy
              simp only [mem_filter] at hy ⊢
              exact ⟨hy.1.1, hy.2⟩
          _ ≤ π := fiber_card_le hπ c
    _ = C.card * π := by rw [sum_const, smul_eq_mul]

/-- Cells of a fine level with a point near `z`, counted through any set `B` of coarse
cells containing the coarse cells of all nearby points. -/
theorem cells_near_mul_le {S : Finset Plane} {gj gk : Plane → Fin 2 → ℤ} {πj πk : ℕ}
    (hnest : ∀ x y, gk x = gk y → gj x = gj y)
    (hπj : ∀ x ∈ S, (S.filter (fun y => gj y = gj x)).card = πj)
    (hπk : ∀ x ∈ S, (S.filter (fun y => gk y = gk x)).card = πk)
    (B : Finset (Fin 2 → ℤ)) (z : Plane) (r : ℝ)
    (hB : ∀ x ∈ S, dist x z ≤ r → gj x ∈ B) :
    ((S.image gk).filter (fun c => ∃ x ∈ S, gk x = c ∧ dist x z ≤ r)).card * πk ≤
      B.card * πj := by
  classical
  set Ck := (S.image gk).filter (fun c => ∃ x ∈ S, gk x = c ∧ dist x z ≤ r)
  rw [← card_filter_mem_cells hπk Ck (filter_subset _ _)]
  calc (S.filter (fun y => gk y ∈ Ck)).card ≤ (S.filter (fun y => gj y ∈ B)).card := by
        apply card_le_card
        intro y hy
        obtain ⟨hyS, hyC⟩ := mem_filter.mp hy
        obtain ⟨-, x, hx, hxc, hxz⟩ := mem_filter.mp hyC
        refine mem_filter.mpr ⟨hyS, ?_⟩
        rw [hnest y x hxc.symm]
        exact hB x hx hxz
    _ ≤ B.card * πj := card_filter_mem_le hπj B

/-- The `9` cells of side `1 / M` around `z`. -/
noncomputable def box9 (M : ℝ) (z : Plane) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset (fun i => Finset.Icc (⌊M * z i⌋ - 1) (⌊M * z i⌋ + 1))

theorem card_box9 (M : ℝ) (z : Plane) : (box9 M z).card = 9 := by
  simp only [box9, Fintype.card_piFinset, Int.card_Icc]
  have h : ∀ a : ℤ, a + 1 + 1 - (a - 1) = 3 := fun a => by ring
  simp [h]

theorem mem_box9 {M r : ℝ} (hM : 0 < M) (hr : M * r ≤ 1) {g : Plane → Fin 2 → ℤ}
    (hg : ∀ x i, g x i = ⌊M * x i⌋) {x z : Plane} (hxz : dist x z ≤ r) :
    g x ∈ box9 M z := by
  simp only [box9, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hc : |x i - z i| ≤ r := (abs_coord_le_dist x z i).trans hxz
  have hc' : |M * x i - M * z i| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos hM]
    calc M * |x i - z i| ≤ M * r := mul_le_mul_of_nonneg_left hc hM.le
      _ ≤ 1 := hr
  have h1 := (abs_le.mp hc').1
  have h2 := (abs_le.mp hc').2
  rw [hg]
  constructor
  · have := Int.floor_le_floor (show M * z i - 1 ≤ M * x i by linarith)
    rwa [Int.floor_sub_one] at this
  · have := Int.floor_le_floor (show M * x i ≤ M * z i + 1 by linarith)
    rwa [Int.floor_add_one] at this

/-- The total of a uniform set: `#S = #cells * π`. -/
theorem card_eq_cells_mul {S : Finset Plane} {g : Plane → Fin 2 → ℤ} {π : ℕ}
    (hπ : ∀ x ∈ S, (S.filter (fun y => g y = g x)).card = π) :
    S.card = (S.image g).card * π := by
  classical
  have := card_filter_mem_cells hπ (S.image g) (subset_refl _)
  rw [← this]
  congr 1
  ext y
  simp only [mem_filter]
  exact ⟨fun hy => ⟨hy, mem_image_of_mem g hy⟩, fun h => h.1⟩

theorem pop_pos {S : Finset Plane} {g : Plane → Fin 2 → ℤ} {π : ℕ}
    (hπ : ∀ x ∈ S, (S.filter (fun y => g y = g x)).card = π) (hS : S.Nonempty) : 0 < π := by
  obtain ⟨x, hx⟩ := hS
  rw [← hπ x hx]
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩

/-- Fine Frostman counts transfer to occupied cells (same exponent). -/
theorem cells_ball_of_frostman {S : Finset Plane} {g : Plane → Fin 2 → ℤ} {π : ℕ}
    {ρ η t M : ℝ} (hM : 0 < M) (hg : ∀ x i, g x i = ⌊M * x i⌋)
    (hπ : ∀ x ∈ S, (S.filter (fun y => g y = g x)).card = π)
    (hS : S.Nonempty) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (ht0 : 0 ≤ t) (ht2 : t ≤ 2)
    (hρM : ρ ≤ 6 / M)
    (hfrost : ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((S.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ t * S.card)
    (z : Plane) (r : ℝ) (hr : 6 / M ≤ r) :
    (((S.image g).filter (fun c => ∃ x ∈ S, g x = c ∧ dist x z ≤ r)).card : ℝ) ≤
      (2 * ρ ^ (-η)) * r ^ t * (S.image g).card := by
  classical
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hone : 1 ≤ ρ ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ0 hρ1 (by linarith)
  have hπpos := pop_pos hπ hS
  have hSπ := card_eq_cells_mul hπ
  set Ck := (S.image g).filter (fun c => ∃ x ∈ S, g x = c ∧ dist x z ≤ r)
  have hCk : Ck.card ≤ (S.image g).card := card_le_card (filter_subset _ _)
  have h2M : 2 / M ≤ r / 3 := by
    have : 2 / M = (6 / M) / 3 := by ring
    linarith
  have hrt : 0 ≤ r ^ t := Real.rpow_nonneg hr0.le t
  have himg : (0 : ℝ) ≤ (S.image g).card := Nat.cast_nonneg _
  by_cases hbig : r + 2 / M ≤ 1
  · have hpts : Ck.card * π ≤ (S.filter (fun x => dist x z ≤ r + 2 / M)).card := by
      rw [← card_filter_mem_cells hπ Ck (filter_subset _ _)]
      apply card_le_card
      intro y hy
      obtain ⟨hyS, hyC⟩ := mem_filter.mp hy
      obtain ⟨-, x, hx, hxc, hxz⟩ := mem_filter.mp hyC
      refine mem_filter.mpr ⟨hyS, ?_⟩
      have hd := dist_lt_of_floor_eq hM hg hxc.symm
      have := dist_triangle y x z
      linarith
    have hf := hfrost z (r + 2 / M) (by linarith [hρM, hr, show (0:ℝ) ≤ 2 / M by positivity]) hbig
    have hpow : (r + 2 / M) ^ t ≤ 2 * r ^ t := by
      calc (r + 2 / M) ^ t ≤ ((4 / 3) * r) ^ t :=
            Real.rpow_le_rpow (by positivity) (by linarith) ht0
        _ = (4 / 3) ^ t * r ^ t := Real.mul_rpow (by norm_num) hr0.le
        _ ≤ (4 / 3) ^ (2 : ℝ) * r ^ t := by
            apply mul_le_mul_of_nonneg_right _ hrt
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
        _ ≤ 2 * r ^ t := by
            apply mul_le_mul_of_nonneg_right _ hrt
            norm_num
    have hπr : (0 : ℝ) < π := by exact_mod_cast hπpos
    have key : (Ck.card : ℝ) * π ≤ (2 * ρ ^ (-η) * r ^ t * (S.image g).card) * π := by
      calc (Ck.card : ℝ) * π ≤ (S.filter (fun x => dist x z ≤ r + 2 / M)).card := by
            exact_mod_cast hpts
        _ ≤ ρ ^ (-η) * (r + 2 / M) ^ t * S.card := hf
        _ ≤ ρ ^ (-η) * (2 * r ^ t) * S.card := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 * ρ ^ (-η) * r ^ t * (S.image g).card) * π := by
            rw [hSπ]; push_cast; ring
    exact le_of_mul_le_mul_right key hπr
  · push Not at hbig
    have hr34 : 3 / 4 ≤ r := by linarith
    have hrt' : 9 / 16 ≤ r ^ t := by
      calc (9 / 16 : ℝ) = (3 / 4) ^ (2 : ℝ) := by norm_num
        _ ≤ (3 / 4) ^ t := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht2
        _ ≤ r ^ t := Real.rpow_le_rpow (by norm_num) hr34 ht0
    calc (Ck.card : ℝ) ≤ (S.image g).card := by exact_mod_cast hCk
      _ = 1 * 1 * (S.image g).card := by ring
      _ ≤ (2 * ρ ^ (-η)) * r ^ t * (S.image g).card := by
          apply mul_le_mul_of_nonneg_right _ himg
          nlinarith


/-! ### Dyadic levels -/

/-- The block grid at level `j` is determined by the grid at any finer level `k`. -/
theorem level_nest {q : ℕ → Plane → Fin 2 → ℤ} {N : ℕ}
    (hq : ∀ j x i, q j x i = ⌊(2 : ℝ) ^ (N * j) * x i⌋) {j k : ℕ} (hjk : j ≤ k)
    {x y : Plane} (hxy : q k x = q k y) : q j x = q j y := by
  funext i
  have h := congrFun hxy i
  rw [hq, hq] at h ⊢
  have hsplit : (2 : ℝ) ^ (N * k) = (2 : ℝ) ^ (N * j) * (((2 ^ (N * (k - j)) : ℕ) : ℝ)) := by
    push_cast
    rw [← pow_add]
    congr 1
    rw [← Nat.mul_add, Nat.add_sub_cancel' hjk]
  have hpos : (0 : ℝ) < ((2 ^ (N * (k - j)) : ℕ) : ℝ) := by positivity
  have hx : (2 : ℝ) ^ (N * j) * x i =
      (2 : ℝ) ^ (N * k) * x i / (((2 ^ (N * (k - j)) : ℕ) : ℝ)) := by
    rw [hsplit]; field_simp
  have hy : (2 : ℝ) ^ (N * j) * y i =
      (2 : ℝ) ^ (N * k) * y i / (((2 ^ (N * (k - j)) : ℕ) : ℝ)) := by
    rw [hsplit]; field_simp
  rw [hx, hy, Int.floor_div_natCast, Int.floor_div_natCast, h]

/-- Occupied cells at level `k` near `z` are controlled by the occupied counts of all
coarser levels: lower bounds `(2^(N j))^t ≤ B * #(S.image (q j))` for `j ≤ k` give
`t`-dimensional ball counts of the level-`k` cells down to radius `6 / 2^(N k)`. -/
theorem cells_ball_of_levels {S : Finset Plane} {q : ℕ → Plane → Fin 2 → ℤ} {N k : ℕ}
    {t B : ℝ} (hN : 0 < N) (hq : ∀ j x i, q j x i = ⌊(2 : ℝ) ^ (N * j) * x i⌋)
    (hreg : ∀ j ≤ k, ∀ x ∈ S, ∀ y ∈ S,
      (S.filter (fun z => q j z = q j x)).card = (S.filter (fun z => q j z = q j y)).card)
    (hS : S.Nonempty) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) (hB : 1 ≤ B)
    (hcount : ∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ t ≤ B * (S.image (q j)).card)
    (z : Plane) (r : ℝ) (hr : 6 / (2 : ℝ) ^ (N * k) ≤ r) :
    (((S.image (q k)).filter (fun c => ∃ x ∈ S, q k x = c ∧ dist x z ≤ r)).card : ℝ) ≤
      (36 * B * (2 : ℝ) ^ ((N : ℝ) * t)) * r ^ t * (S.image (q k)).card := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS
  have hpop : ∀ j ≤ k, ∀ x ∈ S,
      (S.filter (fun y => q j y = q j x)).card = (S.filter (fun y => q j y = q j x₀)).card :=
    fun j hj x hx => hreg j hj x hx x₀ hx₀
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hrt : 0 ≤ r ^ t := Real.rpow_nonneg hr0.le t
  have himg : (0 : ℝ) ≤ (S.image (q k)).card := Nat.cast_nonneg _
  have h2t : (2 : ℝ) ^ t ≤ 4 := by
    calc (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
      _ = 4 := by norm_num
  have h2Nt : 1 ≤ (2 : ℝ) ^ ((N : ℝ) * t) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  set Ck := (S.image (q k)).filter (fun c => ∃ x ∈ S, q k x = c ∧ dist x z ≤ r)
  have hCk : Ck.card ≤ (S.image (q k)).card := card_le_card (filter_subset _ _)
  by_cases hhalf : 1 / 2 ≤ r
  · -- trivial range
    have hrt' : 1 / 4 ≤ r ^ t := by
      calc (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) := by norm_num
        _ ≤ (1 / 2) ^ t := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht2
        _ ≤ r ^ t := Real.rpow_le_rpow (by norm_num) hhalf ht0
    calc (Ck.card : ℝ) ≤ (S.image (q k)).card := by exact_mod_cast hCk
      _ = 1 * 1 * (1 * 1) * (S.image (q k)).card := by ring
      _ ≤ (36 * B * (2 : ℝ) ^ ((N : ℝ) * t)) * r ^ t * (S.image (q k)).card := by
          apply mul_le_mul_of_nonneg_right _ himg
          have : 1 ≤ 36 * B * (2 : ℝ) ^ ((N : ℝ) * t) * (1 / 4) := by nlinarith
          nlinarith
  · push Not at hhalf
    -- the coarsest level whose cells have side at least `2 r`
    have hex : ∃ j, 1 < (2 : ℝ) ^ (N * (j + 1)) * (2 * r) := by
      refine ⟨k, ?_⟩
      have hk : (2 : ℝ) ^ (N * k) * (2 * r) ≥ 12 := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (N * k) := by positivity
        rw [div_le_iff₀ hpos] at hr
        linarith
      have hmono : (2 : ℝ) ^ (N * k) ≤ (2 : ℝ) ^ (N * (k + 1)) :=
        pow_le_pow_right₀ (by norm_num) (by nlinarith)
      nlinarith
    set j := Nat.find hex with hjdef
    have hj1 : 1 < (2 : ℝ) ^ (N * (j + 1)) * (2 * r) := Nat.find_spec hex
    have hjle : (2 : ℝ) ^ (N * j) * (2 * r) ≤ 1 := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0]; simp; linarith
      · have := Nat.find_min hex (show j - 1 < j by omega)
        push Not at this
        rwa [Nat.sub_add_cancel hpos] at this
    have hjk : j ≤ k := by
      by_contra hc
      push Not at hc
      have hkj : k + 1 ≤ j := hc
      have := Nat.find_min hex (show k < j by omega)
      apply this
      have hk : (2 : ℝ) ^ (N * k) * (2 * r) ≥ 12 := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (N * k) := by positivity
        rw [div_le_iff₀ hpos] at hr
        linarith
      have hmono : (2 : ℝ) ^ (N * k) ≤ (2 : ℝ) ^ (N * (k + 1)) :=
        pow_le_pow_right₀ (by norm_num) (by nlinarith)
      nlinarith
    -- populations
    set πj := (S.filter (fun y => q j y = q j x₀)).card
    set πk := (S.filter (fun y => q k y = q k x₀)).card
    have hπj := hpop j hjk
    have hπk := hpop k le_rfl
    have hSj := card_eq_cells_mul (g := q j) hπj
    have hSk := card_eq_cells_mul (g := q k) hπk
    have hπkpos : 0 < πk := pop_pos hπk ⟨x₀, hx₀⟩
    have hMj : (0 : ℝ) < (2 : ℝ) ^ (N * j) := by positivity
    have hbox : ∀ x ∈ S, dist x z ≤ r → q j x ∈ box9 ((2 : ℝ) ^ (N * j)) z := by
      intro x _ hxz
      exact mem_box9 hMj (by nlinarith) (fun x i => hq j x i) hxz
    have hmain := cells_near_mul_le (S := S) (gj := q j) (gk := q k)
      (fun x y hxy => level_nest hq hjk hxy) hπj hπk _ z r hbox
    rw [card_box9] at hmain
    -- `#Ck * πk ≤ 9 πj`, `#S = Hj πj = Hk πk`
    have hHj := hcount j hjk
    have hHjpos : (0 : ℝ) < (S.image (q j)).card := by
      exact_mod_cast card_pos.mpr ⟨q j x₀, mem_image_of_mem _ hx₀⟩
    have hπkr : (0 : ℝ) < πk := by exact_mod_cast hπkpos
    have hkey : (Ck.card : ℝ) * (S.image (q j)).card ≤ 9 * (S.image (q k)).card := by
      have h1 : (Ck.card : ℝ) * πk ≤ 9 * πj := by exact_mod_cast hmain
      have h2 : ((S.image (q j)).card : ℝ) * πj = ((S.image (q k)).card : ℝ) * πk := by
        exact_mod_cast hSj.symm.trans hSk
      have h3 : (Ck.card : ℝ) * (S.image (q j)).card * πk ≤
          9 * (S.image (q k)).card * πk := by
        calc (Ck.card : ℝ) * (S.image (q j)).card * πk
            = ((Ck.card : ℝ) * πk) * (S.image (q j)).card := by ring
          _ ≤ (9 * πj) * (S.image (q j)).card :=
              mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          _ = 9 * (((S.image (q j)).card : ℝ) * πj) := by ring
          _ = 9 * (S.image (q k)).card * πk := by rw [h2]; ring
      exact le_of_mul_le_mul_right h3 hπkr
    -- the side of a level-`j` cell is less than `2^N * 2 r`
    have hside : 1 ≤ (2 : ℝ) ^ (N * j) * ((2 : ℝ) ^ N * (2 * r)) := by
      have : (2 : ℝ) ^ (N * (j + 1)) = (2 : ℝ) ^ (N * j) * (2 : ℝ) ^ N := by
        rw [← pow_add]; ring_nf
      nlinarith
    have hpowt : 1 ≤ ((2 : ℝ) ^ (N * j)) ^ t * ((2 : ℝ) ^ ((N : ℝ) * t) * (2 * r) ^ t) := by
      have h := Real.rpow_le_rpow (by norm_num) hside ht0
      rw [Real.one_rpow, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)] at h
      have hN' : ((2 : ℝ) ^ N) ^ t = (2 : ℝ) ^ ((N : ℝ) * t) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [hN'] at h
      linarith
    have h2r : (2 * r) ^ t ≤ 4 * r ^ t := by
      rw [Real.mul_rpow (by norm_num) hr0.le]
      exact mul_le_mul_of_nonneg_right h2t hrt
    have hfin : (Ck.card : ℝ) ≤ 9 * B * ((2 : ℝ) ^ ((N : ℝ) * t) * (2 * r) ^ t) *
        (S.image (q k)).card := by
      have hX : (0 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * t) * (2 * r) ^ t := by positivity
      calc (Ck.card : ℝ) ≤ (Ck.card : ℝ) *
            (((2 : ℝ) ^ (N * j)) ^ t * ((2 : ℝ) ^ ((N : ℝ) * t) * (2 * r) ^ t)) :=
            le_mul_of_one_le_right (Nat.cast_nonneg _) hpowt
        _ = ((2 : ℝ) ^ (N * j)) ^ t * (Ck.card : ℝ) *
            ((2 : ℝ) ^ ((N : ℝ) * t) * (2 * r) ^ t) := by ring
        _ ≤ (B * (S.image (q j)).card) * (Ck.card : ℝ) *
            ((2 : ℝ) ^ ((N : ℝ) * t) * (2 * r) ^ t) := by
            apply mul_le_mul_of_nonneg_right _ hX
            exact mul_le_mul_of_nonneg_right hHj (Nat.cast_nonneg _)
        _ = B * ((Ck.card : ℝ) * (S.image (q j)).card) *
            ((2 : ℝ) ^ ((N : ℝ) * t) * (2 * r) ^ t) := by ring
        _ ≤ B * (9 * (S.image (q k)).card) * ((2 : ℝ) ^ ((N : ℝ) * t) * (2 * r) ^ t) := by
            apply mul_le_mul_of_nonneg_right _ hX
            exact mul_le_mul_of_nonneg_left hkey (by linarith)
        _ = 9 * B * ((2 : ℝ) ^ ((N : ℝ) * t) * (2 * r) ^ t) * (S.image (q k)).card := by ring
    calc (Ck.card : ℝ) ≤ 9 * B * ((2 : ℝ) ^ ((N : ℝ) * t) * (2 * r) ^ t) *
          (S.image (q k)).card := hfin
      _ ≤ 9 * B * ((2 : ℝ) ^ ((N : ℝ) * t) * (4 * r ^ t)) * (S.image (q k)).card := by
          apply mul_le_mul_of_nonneg_right _ himg
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_left h2r (by positivity)
      _ = (36 * B * (2 : ℝ) ^ ((N : ℝ) * t)) * r ^ t * (S.image (q k)).card := by ring

end Submission.Lib.BR3CoarseKaufman
