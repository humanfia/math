import Mathlib
import Submission.Lib.HS304HomotopyMaps
import Submission.Obl.hs304_simply_connected_cw_comparison.Cubes
import Submission.Obl.hs304_first_nonzero_hurewicz.Connectivity

/-!
# Homotopy groups of a cellular model

For a cellular model `f : W → Y` (see `Interface.lean`):
* every point of `Y` is the image of a point of `skel 1` (a `0`-cell);
* at a basepoint in `skel 1`, `f` induces bijections on every `π_(n+1)`;
* `W` is path connected, and simply connected when `Y` is.
-/

namespace Submission.Obl.hs304_simply_connected_cw_comparison

open scoped unitInterval Topology
open Submission.Lib.HS304HomotopyMaps

variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y] {f : C(W, Y)}
  {skel : ℕ → Set W}

/-- A homotopy relative to `S` from a continuous map of `I × X` with the right ends. -/
def mkHomotopyRel {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {f₀ f₁ : C(X, Z)}
    {S : Set X} (H : C(I × X, Z)) (h₀ : ∀ x, H (0, x) = f₀ x) (h₁ : ∀ x, H (1, x) = f₁ x)
    (hS : ∀ t, ∀ x ∈ S, H (t, x) = f₀ x) : f₀.HomotopyRel f₁ S where
  toFun := H
  continuous_toFun := H.continuous
  map_zero_left := h₀
  map_one_left := h₁
  prop' t x hx := by simpa using hS t x hx

theorem bdry_zero_eq_empty : Bdry 0 = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false, mem_sphere_zero_iff_norm]
  rw [Subsingleton.elim x 0, norm_zero]
  exact zero_ne_one

theorem bdry_zero_false (x : Bdry 0) : False := by
  have h : (x : Fin 0 → ℝ) ∈ (∅ : Set (Fin 0 → ℝ)) := bdry_zero_eq_empty ▸ x.2
  exact h

/-- A homeomorphism as a continuous map. -/
abbrev hcm {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] (e : X ≃ₜ Z) : C(X, Z) :=
  ⟨e, e.continuous⟩

@[simp] theorem hcm_apply {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] (e : X ≃ₜ Z)
    (x : X) : hcm e x = e x := rfl

namespace CellularModel

variable (hM : CellularModel f skel)
include hM

theorem skel_le {m n : ℕ} (h : m ≤ n) : skel m ⊆ skel n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.of_le_succ h with h | h
    · exact (ih h).trans (hM.skel_mono n)
    · rw [h]

/-- Every point of `Y` lies under a point of `skel 1`. -/
theorem exists_zeroCell (y : Y) : ∃ w ∈ skel 1, f w = y := by
  have hB : ∀ x : Bdry 0, False := bdry_zero_false
  obtain ⟨w, hw, -, hfw⟩ := hM.lift 0
    ⟨fun x => (hB x).elim, continuous_of_discreteTopology⟩ (fun x => (hB x).elim)
    (ContinuousMap.const _ y) (fun x => (hB x).elim)
  have h0 : (0 : Fin 0 → ℝ) ∈ Disk 0 := Metric.mem_closedBall_self zero_le_one
  exact ⟨w ⟨0, h0⟩, hw _, hfw _⟩

theorem surjective : Function.Surjective f := fun y =>
  let ⟨w, _, hw⟩ := hM.exists_zeroCell y; ⟨w, hw⟩

/-- Lifting of generalized loops based at a `0`-cell. -/
theorem genLoop_lift {n : ℕ} (hn : 1 ≤ n) {w : W} (hw : w ∈ skel 1)
    (p : GenLoop (Fin n) Y (f w)) : ∃ q : GenLoop (Fin n) W w, f.comp q.val = p.val := by
  let v : C(Disk n, Y) := p.val.comp (hcm (cubeDisk n).symm)
  have hu : ∀ x : Bdry n, (ContinuousMap.const (Bdry n) w) x ∈ skel n :=
    fun _ => hM.skel_le hn hw
  obtain ⟨w', -, hbd, hfw⟩ := hM.lift n (ContinuousMap.const _ w) hu v (by
    intro x
    simp only [ContinuousMap.const_apply, v, ContinuousMap.comp_apply,
      hcm_apply]
    exact (p.2 _ ((cubeDisk_symm_mem_boundary_iff n _).mpr x.2)).symm)
  refine ⟨⟨w'.comp (hcm (cubeDisk n)), fun t ht => ?_⟩, ?_⟩
  · have hmem := (cubeDisk_mem_bdry_iff n t).mpr ht
    have := hbd ⟨_, hmem⟩
    simpa using this
  · ext t
    simp only [ContinuousMap.comp_apply, hcm_apply, hfw, v,
      Homeomorph.symm_apply_apply]

/-- Cellular replacement of a generalized loop based at a `0`-cell. -/
theorem genLoop_cellular {n : ℕ} (hn : 1 ≤ n) {w : W} (hw : w ∈ skel 1)
    (p : GenLoop (Fin n) W w) :
    ∃ p' : GenLoop (Fin n) W w, (∀ t, p'.val t ∈ skel (n + 1)) ∧ GenLoop.Homotopic p p' := by
  let g : C(Disk n, W) := p.val.comp (hcm (cubeDisk n).symm)
  have hgb : ∀ x : Disk n, (x : Fin n → ℝ) ∈ Bdry n → g x = w := fun x hx =>
    p.2 _ ((cubeDisk_symm_mem_boundary_iff n x).mpr hx)
  obtain ⟨g', hg', ⟨R⟩⟩ := hM.approx n g (fun x => by
    rw [hgb _ x.2]; exact hM.skel_le hn hw)
  have hfix : ∀ t ∈ Cube.boundary (Fin n), g (cubeDisk n t) = p.val t := fun t _ => by
    simp [g]
  refine ⟨⟨g'.comp (hcm (cubeDisk n)), fun t ht => ?_⟩, fun t => hg' _, ?_⟩
  · have hb := (cubeDisk_mem_bdry_iff n t).mpr ht
    have hgw : g (cubeDisk n t) = w := hgb _ hb
    have hmem : cubeDisk n t ∈ {x | g x ∈ skel (n + 1)} := by
      simp only [Set.mem_ofPred_eq, hgw]; exact hM.skel_le (by omega) hw
    simp only [ContinuousMap.comp_apply, hcm_apply]
    rw [← R.fst_eq_snd hmem, hgw]
  · refine ⟨mkHomotopyRel (R.toContinuousMap.comp
      (ContinuousMap.prodMap (ContinuousMap.id I) (hcm (cubeDisk n)))) ?_ ?_ ?_⟩
    · intro t; simp [g]
    · intro t; simp
    · intro s t ht
      have hb := (cubeDisk_mem_bdry_iff n t).mpr ht
      have hmem : cubeDisk n t ∈ {x | g x ∈ skel (n + 1)} := by
        simp only [Set.mem_ofPred_eq, hgb _ hb]; exact hM.skel_le (by omega) hw
      have := R.eq_fst s hmem
      change R (s, cubeDisk n t) = _
      rw [this]; simp [g]

/-- Lifting a homotopy between cellular generalized loops. -/
theorem genLoop_homotopic_of_cellular {n : ℕ} {w : W}
    (p q : GenLoop (Fin n) W w) (hp : ∀ t, p.val t ∈ skel (n + 1))
    (hq : ∀ t, q.val t ∈ skel (n + 1))
    (H : (f.comp p.val).HomotopyRel (f.comp q.val) (Cube.boundary (Fin n))) :
    GenLoop.Homotopic p q := by
  let v : C(Disk (n + 1), Y) := H.toContinuousMap.comp (hcm (cylDisk n).symm)
  let a : Bdry (n + 1) → I × (Fin n → I) := fun x => (cylDisk n).symm (toDisk x)
  have ha : Continuous a := (cylDisk n).symm.continuous.comp (by fun_prop)
  have hab : ∀ x, ((a x).1 = 0 ∨ (a x).1 = 1) ∨ (a x).2 ∈ Cube.boundary (Fin n) := by
    intro x
    have := (cylDisk_mem_bdry_iff n (a x).1 (a x).2).mp (by
      simp only [a, Prod.mk.eta, Homeomorph.apply_symm_apply]; exact x.2)
    exact this
  let u : C(Bdry (n + 1), W) := ⟨fun x => if ((a x).1 : ℝ) ≤ 1 / 2 then p.val (a x).2
      else q.val (a x).2, by
    apply Continuous.if_le
    · exact p.val.continuous.comp (continuous_snd.comp ha)
    · exact q.val.continuous.comp (continuous_snd.comp ha)
    · exact continuous_subtype_val.comp (continuous_fst.comp ha)
    · exact continuous_const
    · intro x hx
      rcases hab x with (h | h) | h
      · rw [h] at hx; norm_num at hx
      · rw [h] at hx; norm_num at hx
      · rw [p.2 _ h, q.2 _ h]⟩
  have hu : ∀ x, u x ∈ skel (n + 1) := by
    intro x; simp only [u, ContinuousMap.coe_mk]; split_ifs
    · exact hp _
    · exact hq _
  have hcompat : ∀ x : Bdry (n + 1), f (u x) = v (toDisk x) := by
    intro x
    simp only [u, v, ContinuousMap.coe_mk, ContinuousMap.comp_apply,
      hcm_apply]
    change _ = H (a x)
    rcases hab x with (h | h) | h
    · have h' : a x = (0, (a x).2) := Prod.ext h rfl
      rw [h', H.apply_zero]
      have h12 : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
      rw [if_pos h12]; rfl
    · have h' : a x = (1, (a x).2) := Prod.ext h rfl
      rw [h', H.apply_one]
      have h12 : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
      rw [if_neg h12]; rfl
    · have h' : a x = ((a x).1, (a x).2) := rfl
      rw [h', H.eq_fst _ h]
      split_ifs
      · rfl
      · simp only [ContinuousMap.comp_apply, p.2 _ h, q.2 _ h]
  obtain ⟨w', -, hbd, hfw⟩ := hM.lift (n + 1) u hu v hcompat
  have key : ∀ (t : I) (y : Fin n → I), ((t = 0 ∨ t = 1) ∨ y ∈ Cube.boundary (Fin n)) →
      w' (cylDisk n (t, y)) = if (t : ℝ) ≤ 1 / 2 then p.val y else q.val y := by
    intro t y hty
    have hmem := (cylDisk_mem_bdry_iff n t y).mpr hty
    have := hbd ⟨_, hmem⟩
    simp only [u, a, ContinuousMap.coe_mk] at this
    convert this using 2 <;> simp
  refine ⟨mkHomotopyRel (w'.comp (hcm (cylDisk n))) ?_ ?_ ?_⟩
  · intro y; simpa using key 0 y (Or.inl (Or.inl rfl))
  · intro y
    have h12 : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    have := key 1 y (Or.inl (Or.inr rfl))
    rw [if_neg h12] at this
    simpa using this
  · intro t y hy
    simp only [ContinuousMap.comp_apply, hcm_apply]
    rw [key t y (Or.inr hy)]
    split_ifs
    · rfl
    · rw [p.2 _ hy, q.2 _ hy]

theorem genLoop_injective {n : ℕ} (hn : 1 ≤ n) {w : W} (hw : w ∈ skel 1)
    (p q : GenLoop (Fin n) W w)
    (h : (f.comp p.val).HomotopicRel (f.comp q.val) (Cube.boundary (Fin n))) :
    GenLoop.Homotopic p q := by
  obtain ⟨p', hp', hpp'⟩ := hM.genLoop_cellular hn hw p
  obtain ⟨q', hq', hqq'⟩ := hM.genLoop_cellular hn hw q
  have h' : (f.comp p'.val).HomotopicRel (f.comp q'.val) (Cube.boundary (Fin n)) :=
    ((ContinuousMap.HomotopicRel.comp_continuousMap hpp' f).symm.trans h).trans
      (ContinuousMap.HomotopicRel.comp_continuousMap hqq' f)
  exact (hpp'.trans (hM.genLoop_homotopic_of_cellular p' q' hp' hq' h'.some)).trans hqq'.symm

/-- `f` induces bijections on positive homotopy groups at `0`-cells. -/
theorem pi_bijective (n : ℕ) {w : W} (hw : w ∈ skel 1) :
    Function.Bijective (inducedMapHom n w f) := by
  constructor
  · intro a b hab
    induction a using Quotient.inductionOn with | h p => ?_
    induction b using Quotient.inductionOn with | h q => ?_
    exact Quotient.sound (hM.genLoop_injective (by omega) hw p q (Quotient.exact hab))
  · intro b
    induction b using Quotient.inductionOn with | h p => ?_
    obtain ⟨q, hq⟩ := hM.genLoop_lift (by omega) hw p
    refine ⟨Quotient.mk' q, ?_⟩
    change Quotient.mk' _ = Quotient.mk' _
    congr 1
    exact Subtype.ext hq

/-- Every point of `W` is joined to a `0`-cell. -/
theorem joined_zeroCell (x : W) : ∃ w ∈ skel 1, Joined x w := by
  let g : C(Disk 0, W) := ContinuousMap.const _ x
  obtain ⟨g', hg', ⟨R⟩⟩ := hM.approx 0 g (fun x => (bdry_zero_false x).elim)
  have h0 : (0 : Fin 0 → ℝ) ∈ Disk 0 := Metric.mem_closedBall_self zero_le_one
  refine ⟨g' ⟨0, h0⟩, hg' _, ⟨{
    toFun := fun t => R (t, ⟨0, h0⟩)
    continuous_toFun := by fun_prop
    source' := by simp only [ContinuousMap.HomotopyWith.apply_zero]; rfl
    target' := by simp only [ContinuousMap.HomotopyWith.apply_one] }⟩⟩

/-- Any two `0`-cells are joined. -/
theorem joined_zeroCells [PathConnectedSpace Y] {w₀ w₁ : W} (h₀ : w₀ ∈ skel 1)
    (h₁ : w₁ ∈ skel 1) : Joined w₀ w₁ := by
  let γ : Path (f w₀) (f w₁) := PathConnectedSpace.somePath _ _
  have hb : ∀ x : Bdry 1, (x : Fin 1 → ℝ) 0 = -1 ∨ (x : Fin 1 → ℝ) 0 = 1 := by
    intro x
    obtain ⟨i, hi⟩ := (mem_bdry_iff _ (mem_closedBall_zero_iff.mp (toDisk x).2)).mp x.2
    rw [Subsingleton.elim i 0] at hi
    rcases abs_eq zero_le_one |>.mp hi with h | h
    · exact Or.inr h
    · exact Or.inl h
  let u : C(Bdry 1, W) := ⟨fun x => if (x : Fin 1 → ℝ) 0 ≤ 0 then w₀ else w₁, by
    apply Continuous.if_le continuous_const continuous_const
      ((continuous_apply 0).comp continuous_subtype_val) continuous_const
    intro x hx
    change (x : Fin 1 → ℝ) 0 = 0 at hx
    rcases hb x with h | h <;> rw [h] at hx <;> norm_num at hx⟩
  let c : C(Disk 1, I) := ⟨fun x => (cubeDisk 1).symm x 0, by fun_prop⟩
  let v : C(Disk 1, Y) := γ.toContinuousMap.comp c
  have hc : ∀ x : Bdry 1, ((x : Fin 1 → ℝ) 0 = -1 → c (toDisk x) = 0) ∧
      ((x : Fin 1 → ℝ) 0 = 1 → c (toDisk x) = 1) := by
    intro x
    constructor <;> intro h <;> ext <;>
      simp [c, cubeDisk, Homeomorph.symm, h]
  obtain ⟨w', -, hbd, -⟩ := hM.lift 1 u (fun x => by
    simp only [u, ContinuousMap.coe_mk]; split_ifs
    · exact h₀
    · exact h₁) v (by
    intro x
    simp only [u, v, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
    rcases hb x with h | h
    · rw [if_pos (by rw [h]; norm_num), (hc x).1 h]; simp
    · rw [if_neg (by rw [h]; norm_num), (hc x).2 h]; simp)
  have hend : ∀ t : I, (t = 0 ∨ t = 1) →
      w' (cubeDisk 1 (fun _ => t)) = if t = 0 then w₀ else w₁ := by
    intro t ht
    have hmem := (cubeDisk_mem_bdry_iff 1 (fun _ => t)).mpr ⟨0, ht⟩
    have := hbd ⟨_, hmem⟩
    simp only [u, ContinuousMap.coe_mk, cubeDisk_apply] at this
    convert this using 1
    rcases ht with rfl | rfl <;> norm_num
  refine ⟨{
    toFun := fun t => w' (cubeDisk 1 (fun _ => t))
    continuous_toFun := by fun_prop
    source' := by simpa using hend 0 (Or.inl rfl)
    target' := by simpa using hend 1 (Or.inr rfl) }⟩

theorem pathConnectedSpace [PathConnectedSpace Y] : PathConnectedSpace W := by
  obtain ⟨y⟩ := PathConnectedSpace.nonempty (X := Y)
  obtain ⟨w, -, -⟩ := hM.exists_zeroCell y
  refine ⟨⟨w⟩, fun x y => ?_⟩
  obtain ⟨wx, hwx, hx⟩ := hM.joined_zeroCell x
  obtain ⟨wy, hwy, hy⟩ := hM.joined_zeroCell y
  exact (hx.trans (hM.joined_zeroCells hwx hwy)).trans hy.symm

theorem simplyConnectedSpace [SimplyConnectedSpace Y] : SimplyConnectedSpace W := by
  have := hM.pathConnectedSpace
  apply Submission.Obl.hs304_first_nonzero_hurewicz.simplyConnected_of_pi_one
  intro x
  obtain ⟨w, hw, hxw⟩ := hM.joined_zeroCell x
  have hY : Subsingleton (HomotopyGroup.Pi 1 Y (f w)) := by
    have : Subsingleton (FundamentalGroup Y (f w)) :=
      inferInstanceAs (Subsingleton (Path.Homotopic.Quotient (f w) (f w)))
    exact (HomotopyGroup.pi1EquivFundamentalGroup (X := Y) (x := f w)).injective.subsingleton
  have hW : Subsingleton (HomotopyGroup.Pi 1 W w) :=
    (hM.pi_bijective 0 hw).1.subsingleton
  have e : HomotopyGroup.Pi 1 W x ≃ HomotopyGroup.Pi 1 W w :=
    (HomotopyGroup.pi1EquivFundamentalGroup.trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath hxw.somePath).toEquiv).trans
      HomotopyGroup.pi1EquivFundamentalGroup.symm
  exact e.injective.subsingleton

end CellularModel

end Submission.Obl.hs304_simply_connected_cw_comparison
