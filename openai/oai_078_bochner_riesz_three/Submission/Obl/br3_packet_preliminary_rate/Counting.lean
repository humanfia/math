import Submission.Obl.br3_packet_preliminary_rate.Scales
import Submission.Obl.br3_restricted_root_packet_bounds.Packing

/-!
# Counting atoms, sites, time boxes and coarse cells

* The root atoms of one color are `ρ₀`-separated in phase space and have centers in the
  `R`-ball, so there are at most `J (8 R/ρ₀ + 2)^4` atoms (accepted o043 packing).
* The sites of one color and one time box are separated at the scales `(ρ_t, σ_t)` in
  velocity and in position transported to the box center, which lies in the `2R`-ball; so
  there are at most `J 2^(n_t) (8 R/ρ_t + 2)^2 (16 R/σ_t + 2)^2` sites.
* The time boxes of the sites are among the `2^(n_t)` dyadic boxes.
* An atom is a potential contributor of at most `(2r+1)^2 (2r+5)^2` coarse cells of one box.
-/

namespace Submission.Obl.br3_packet_preliminary_rate

open Finset

theorem norm_smul_inv_sub {h : ℝ} (hh : 0 < h) (p q : E2) :
    ‖h⁻¹ • p - h⁻¹ • q‖ = ‖p - q‖ / h := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
  ring

theorem norm_smul_inv_sub_zero_le {h R : ℝ} (hh : 0 < h) {p : E2} (hp : ‖p‖ ≤ R) :
    ‖h⁻¹ • p - 0‖ ≤ R / h := by
  rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hp hh.le

/-- A separation at scale `h` is a unit separation after rescaling by `h⁻¹`. -/
theorem one_le_norm_smul_inv_sub {h : ℝ} (hh : 0 < h) {p q : E2} (hpq : h ≤ ‖p - q‖) :
    1 ≤ ‖h⁻¹ • p - h⁻¹ • q‖ := by
  rw [norm_smul_inv_sub hh]
  exact (one_le_div hh).mpr hpq

namespace PacketSystem

variable {S : PacketSystem} {B : ClassBounds}

/-- **Atom count.** -/
theorem card_atoms_le (hB : B.Valid) (hS : S.InClass B) :
    (S.n : ℝ) ≤ B.J * ((8 * (B.R / S.ρ0) + 2) ^ 2 * (8 * (B.R / S.ρ0) + 2) ^ 2) := by
  classical
  have hρ0 := rho0_pos hS
  have hR : 0 ≤ B.R / S.ρ0 := div_nonneg (by linarith [hB.2.2.2.2.1]) hρ0.le
  obtain ⟨-, -, -, -, -, -, -, -, hcols, hseps, hη, -⟩ := hS
  have hcard : (Finset.univ : Finset (Fin S.n)).card =
      ∑ c ∈ Finset.range B.J, (Finset.univ.filter (fun i => S.col i = c)).card :=
    Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_range.mpr (hcols i))
  have hfib : ∀ c ∈ Finset.range B.J,
      ((Finset.univ.filter (fun i => S.col i = c)).card : ℝ) ≤
        (8 * (B.R / S.ρ0) + 2) ^ 2 * (8 * (B.R / S.ρ0) + 2) ^ 2 := by
    intro c _
    refine Submission.Obl.br3_restricted_root_packet_bounds.phase_space_count_le _
      (fun i => S.ρ0⁻¹ • S.V i) (fun i => S.ρ0⁻¹ • S.X i) ?_ 0 0 hR hR ?_ ?_
    · intro i hi j hj hij
      have hc : S.col i = S.col j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      rcases hseps i j hij hc with h | h
      · exact Or.inl (one_le_norm_smul_inv_sub hρ0 h)
      · exact Or.inr (one_le_norm_smul_inv_sub hρ0 h)
    · intro i _
      exact norm_smul_inv_sub_zero_le hρ0 (hη i).1
    · intro i _
      exact norm_smul_inv_sub_zero_le hρ0 (hη i).2.1
  have hn : (S.n : ℝ) = ((Finset.univ : Finset (Fin S.n)).card : ℝ) := by simp
  rw [hn, hcard]
  push_cast
  calc ∑ c ∈ Finset.range B.J, ((Finset.univ.filter (fun i => S.col i = c)).card : ℝ)
      ≤ ∑ c ∈ Finset.range B.J,
          (8 * (B.R / S.ρ0) + 2) ^ 2 * (8 * (B.R / S.ρ0) + 2) ^ 2 := Finset.sum_le_sum hfib
    _ = _ := by simp

theorem box_eq_index (x : ℝ) : S.box x = TimeBoxes.index S.nt x := rfl

theorem box_mem_Ico (hS : S.InClass B) (O : Fin S.m) :
    S.box (S.c O) ∈ Finset.Ico (0 : ℤ) (2 ^ S.nt) := by
  obtain ⟨h0, h1, -, -⟩ := TimeBoxes.index_bounds S.nt (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O).1
  exact Finset.mem_Ico.mpr ⟨h0, h1⟩

theorem card_Ico_two_pow (N : ℕ) : (Finset.Ico (0 : ℤ) (2 ^ N)).card = 2 ^ N := by
  rw [Int.card_Ico, sub_zero]
  exact_mod_cast Int.toNat_natCast (2 ^ N)

theorem boxCenter_mem (hS : S.InClass B) (O : Fin S.m) :
    S.boxCenter (S.box (S.c O)) ∈ Set.Icc (0 : ℝ) 1 :=
  TimeBoxes.center_mem S.nt (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O).1

theorem norm_refPos_le (hS : S.InClass B) (O : Fin S.m) : ‖S.refPos O‖ ≤ 2 * B.R := by
  have hC := boxCenter_mem hS O
  obtain ⟨hc, hW, hY, -⟩ := hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O
  have habs : |S.boxCenter (S.box (S.c O)) - S.c O| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hC.1, hC.2, hc.1, hc.2]
  unfold refPos
  calc ‖S.Y O + (S.boxCenter (S.box (S.c O)) - S.c O) • S.W O‖
      ≤ ‖S.Y O‖ + ‖(S.boxCenter (S.box (S.c O)) - S.c O) • S.W O‖ := norm_add_le _ _
    _ = ‖S.Y O‖ + |S.boxCenter (S.box (S.c O)) - S.c O| * ‖S.W O‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ B.R + 1 * B.R := by
        gcongr
    _ = 2 * B.R := by ring

/-- **Site count.** -/
theorem card_sites_le (hB : B.Valid) (hS : S.InClass B) :
    (S.m : ℝ) ≤ B.J * 2 ^ S.nt *
      ((8 * (B.R / S.ρt) + 2) ^ 2 * (8 * (2 * B.R / S.σt) + 2) ^ 2) := by
  classical
  have hρt := rhot_pos hS
  have hσt := sigmat_pos hS
  have hR1 := hB.2.2.2.2.1
  have hK : 0 ≤ B.R / S.ρt := div_nonneg (by linarith) hρt.le
  have hr : 0 ≤ 2 * B.R / S.σt := div_nonneg (by linarith) hσt.le
  have hmaps : ∀ O ∈ (Finset.univ : Finset (Fin S.m)),
      (S.scol O, S.box (S.c O)) ∈ Finset.range B.J ×ˢ Finset.Ico (0 : ℤ) (2 ^ S.nt) :=
    fun O _ => Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hS.2.2.2.2.2.2.2.2.2.2.2.1 O), box_mem_Ico hS O⟩
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ x ∈ Finset.range B.J ×ˢ Finset.Ico (0 : ℤ) (2 ^ S.nt),
      ((Finset.univ.filter (fun O => (S.scol O, S.box (S.c O)) = x)).card : ℝ) ≤
        (8 * (B.R / S.ρt) + 2) ^ 2 * (8 * (2 * B.R / S.σt) + 2) ^ 2 := by
    intro x _
    refine Submission.Obl.br3_restricted_root_packet_bounds.phase_space_count_le _
      (fun O => S.ρt⁻¹ • S.W O) (fun O => S.σt⁻¹ • S.refPos O) ?_ 0 0 hK hr ?_ ?_
    · intro O hO O' hO' hOO'
      have h1 := (mem_filter.mp hO).2
      have h2 := (mem_filter.mp hO').2
      have hx : (S.scol O, S.box (S.c O)) = (S.scol O', S.box (S.c O')) := h1.trans h2.symm
      rcases hS.2.2.2.2.2.2.2.2.2.2.2.2.1 O O' hOO' (congrArg Prod.fst hx)
          (congrArg Prod.snd hx) with h | h
      · exact Or.inl (one_le_norm_smul_inv_sub hρt h)
      · exact Or.inr (one_le_norm_smul_inv_sub hσt h)
    · intro O _
      exact norm_smul_inv_sub_zero_le hρt (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O).2.1
    · intro O _
      exact norm_smul_inv_sub_zero_le hσt (norm_refPos_le hS O)
  have hm : (S.m : ℝ) = ((Finset.univ : Finset (Fin S.m)).card : ℝ) := by simp
  rw [hm, hcard]
  push_cast
  calc ∑ x ∈ Finset.range B.J ×ˢ Finset.Ico (0 : ℤ) (2 ^ S.nt),
        ((Finset.univ.filter (fun O => (S.scol O, S.box (S.c O)) = x)).card : ℝ)
      ≤ ∑ x ∈ Finset.range B.J ×ˢ Finset.Ico (0 : ℤ) (2 ^ S.nt),
          (8 * (B.R / S.ρt) + 2) ^ 2 * (8 * (2 * B.R / S.σt) + 2) ^ 2 := Finset.sum_le_sum hfib
    _ = _ := by
        rw [Finset.sum_const, Finset.card_product, card_Ico_two_pow, Finset.card_range,
          nsmul_eq_mul]
        push_cast
        ring

/-- **Time boxes.** -/
theorem card_boxes_le (hS : S.InClass B) (s : Finset (Fin S.m)) :
    (s.image (fun O => (S.coarse O).1)).card ≤ 2 ^ S.nt := by
  classical
  calc (s.image (fun O => (S.coarse O).1)).card ≤ (Finset.Ico (0 : ℤ) (2 ^ S.nt)).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨O, -, rfl⟩ := Finset.mem_image.mp hx
        exact box_mem_Ico hS O
    _ = 2 ^ S.nt := card_Ico_two_pow _

/-- The integers `k` with `|a - (k + 1/2)| ≤ r`. -/
theorem nearIdx_mem {a r : ℝ} {k : ℤ} (h : |a - ((k : ℝ) + 1 / 2)| ≤ r) :
    k ∈ Finset.Icc ⌈a - 1 / 2 - r⌉ ⌊a - 1 / 2 + r⌋ := by
  rw [abs_le] at h
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.ceil_le]; linarith
  · rw [Int.le_floor]; linarith

theorem card_nearIdx_le (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((Finset.Icc ⌈a - 1 / 2 - r⌉ ⌊a - 1 / 2 + r⌋).card : ℝ) ≤ 2 * r + 1 := by
  have h := Submission.Obl.br3_restricted_root_packet_bounds.card_int_interval_le
    (a := a - 1 / 2 - r) (b := a - 1 / 2 + r) (by linarith)
  linarith

/-- **Coarse cells of one atom in one box.** -/
theorem card_cells_le (s : Finset (Fin S.m)) {r : ℝ} (hr : 0 ≤ r) (i : Fin S.n) (c : ℤ) :
    (((s.image S.coarse).filter (fun z => z.1 = c ∧ i ∈ S.contrib r z)).card : ℝ) ≤
      (2 * r + 1) ^ 2 * (2 * (r + 2) + 1) ^ 2 := by
  classical
  set I₀ := Finset.Icc ⌈S.V i 0 / S.ρt - 1 / 2 - r⌉ ⌊S.V i 0 / S.ρt - 1 / 2 + r⌋
  set I₁ := Finset.Icc ⌈S.V i 1 / S.ρt - 1 / 2 - r⌉ ⌊S.V i 1 / S.ρt - 1 / 2 + r⌋
  set I₂ := Finset.Icc ⌈S.X i 0 / S.ρt - 1 / 2 - (r + 2)⌉ ⌊S.X i 0 / S.ρt - 1 / 2 + (r + 2)⌋
  set I₃ := Finset.Icc ⌈S.X i 1 / S.ρt - 1 / 2 - (r + 2)⌉ ⌊S.X i 1 / S.ρt - 1 / 2 + (r + 2)⌋
  have hle : ((s.image S.coarse).filter (fun z => z.1 = c ∧ i ∈ S.contrib r z)).card ≤
      ((I₀ ×ˢ I₁) ×ˢ (I₂ ×ˢ I₃)).card := by
    apply Finset.card_le_card_of_injOn (fun z => z.2)
    · intro z hz
      have hz' := (Finset.mem_filter.mp hz).2
      obtain ⟨-, hV, hX⟩ := (S.mem_contrib).mp hz'.2
      simp only [Finset.mem_coe, Finset.mem_product]
      exact ⟨⟨nearIdx_mem hV.1, nearIdx_mem hV.2⟩, ⟨nearIdx_mem hX.1, nearIdx_mem hX.2⟩⟩
    · intro z hz z' hz' heq
      have h1 := (Finset.mem_filter.mp hz).2.1
      have h2 := (Finset.mem_filter.mp hz').2.1
      exact Prod.ext (h1.trans h2.symm) heq
  have hr2 : (0 : ℝ) ≤ r + 2 := by linarith
  calc (((s.image S.coarse).filter (fun z => z.1 = c ∧ i ∈ S.contrib r z)).card : ℝ)
      ≤ (((I₀ ×ˢ I₁) ×ˢ (I₂ ×ˢ I₃)).card : ℝ) := by exact_mod_cast hle
    _ = (I₀.card : ℝ) * I₁.card * (I₂.card * I₃.card) := by
        simp only [Finset.card_product]; push_cast; ring
    _ ≤ (2 * r + 1) * (2 * r + 1) * ((2 * (r + 2) + 1) * (2 * (r + 2) + 1)) := by
        gcongr
        · exact card_nearIdx_le _ hr
        · exact card_nearIdx_le _ hr
        · exact card_nearIdx_le _ hr2
        · exact card_nearIdx_le _ hr2
    _ = (2 * r + 1) ^ 2 * (2 * (r + 2) + 1) ^ 2 := by ring

end PacketSystem

end Submission.Obl.br3_packet_preliminary_rate
