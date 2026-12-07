-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, RealCell.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, RealCell.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.OpenExcision
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The negative real modes and the local group of a free orbit -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.RealCell

open CellHomology Set Topology Module
open Submission.Lib.ModTwoCompactSupports Submission.Lib.RelativeModTwoChains

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Real unstable coordinates are relative to the complement of their origin. -/
def exitSet (A : Set X) : Set (E × X) := {p | p.1 ≠ 0 ∨ p.2 ∈ A}

omit [NormedSpace ℝ E] in
theorem exit_retract {A : Set X} {B : Set Y} (p : C(X,Y)) (i : C(Y,X))
    (hp : MapsTo p A B) (hi : MapsTo i B A) (H : (ContinuousMap.id X).Homotopy (i.comp p))
    (hA : ∀ t x, x ∈ A → H (t,x) ∈ A) {n : ℕ} (h : ExactMod (exitSet E B) n) :
    ExactMod (exitSet E A) n := by
  let f := (ContinuousMap.id E).prodMap p
  let j := (ContinuousMap.id E).prodMap i
  let H' : (ContinuousMap.id _).Homotopy (j.comp f) := {
    toFun z := (z.2.1, H (z.1,z.2.2))
    continuous_toFun := by fun_prop
    map_zero_left x := by simp
    map_one_left x := by ext <;> simp [f,j] }
  exact exactMod_of_retract (A := exitSet E A) (B := exitSet E B) f j (fun _ hx => hx.imp_right fun h => hp h)
    (fun _ hx => hx.imp_right fun h => hi h) H' (fun _ _ hx => hx.imp_right (hA _ _)) h

private abbrev minus (x : X) := ({x} : Set X)ᶜ

def offPoint (c : X) : C(E × minus c, minus ((0:E),c)) where
  toFun z := ⟨(z.1,z.2.val),fun he => z.2.property (congrArg Prod.snd he)⟩
  continuous_toFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

omit [NormedSpace ℝ E] in
theorem offPoint_open (c : X) (hc : IsClosed ({c} : Set X)) : IsOpenEmbedding (offPoint E c) := by
  have hp : IsClosed ({((0:E),c)} : Set (E × X)) := by
    rw [← singleton_prod_singleton]
    exact isClosed_singleton.prod hc
  apply IsOpenEmbedding.of_comp _ hp.isOpen_compl.isOpenEmbedding_subtypeVal
  exact IsOpenEmbedding.id.prodMap hc.isOpen_compl.isOpenEmbedding_subtypeVal

omit [NormedSpace ℝ E] in
/-- After removing one product center, the second factor can be punctured:
the part lost in the first coordinate was already in the exit. -/
theorem punctured_exit (c : X) (hc : IsClosed ({c} : Set X)) (A : Set X) (n : ℕ) :
    ExactMod ((Subtype.val : minus ((0:E),c) → _) ⁻¹' exitSet E A) n ↔
      ExactMod (exitSet E ((Subtype.val : minus c → X) ⁻¹' A)) n := by
  let U : Set (minus ((0:E),c)) := {x | x.val.1 ≠ 0}
  have hu : IsOpen U := isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const
  apply exactMod_excision (offPoint E c) (offPoint_open E c hc) hu (fun _ h => Or.inl h)
  intro x
  by_cases hx : x.val.2 = c
  · exact Or.inr (fun h => x.property (Prod.ext h hx))
  · exact Or.inl ⟨(x.val.1,⟨_,hx⟩),Subtype.ext rfl⟩

theorem exact_origin [FiniteDimensional ℝ E] (n : ℕ) :
    ExactMod (minus (0:E)) n ↔ n+1 ≠ finrank ℝ E := by
  let d := finrank ℝ E
  let e := (LinearEquiv.ofFinrankEq (Fin d → ℝ) E (finrank_fin_fun ℝ)).toContinuousLinearEquiv
  let f : C(Fin d → ℝ,E) := ⟨e,e.continuous⟩
  have hf : f 0 = 0 := map_zero e
  rw [exactMod_iff,compl_compl,← hf]
  exact relative_chart d f e.toHomeomorph.isOpenEmbedding isClosed_singleton n

variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ E] in
theorem contract_factor (n : ℕ) (h : ExactMod (minus (0:E)) n) :
    ExactMod (exitSet E (∅ : Set W)) n := by
  let p : C(E × W,E) := .fst
  let i : C(E,E × W) := (ContinuousMap.id E).prodMk (.const _ 0)
  let H : (ContinuousMap.id _).Homotopy (i.comp p) := {
    toFun z := (z.2.1,(1-z.1.val) • z.2.2)
    continuous_toFun := by fun_prop
    map_zero_left x := by simp
    map_one_left x := by simp [p,i] }
  exact exactMod_of_retract (A := exitSet E (∅ : Set W)) (B := minus (0:E)) p i (fun _ h => h.elim id False.elim) (fun _ h => Or.inl h)
    H (fun _ _ hx => hx) h

/-- At a free circle orbit the finite Borel factor is a sphere. With s real
negative modes and an auxiliary sphere of dimension m, only ordinary degrees
s and s+m can occur. This applies to any finite-dimensional real norm. -/
theorem free_orbit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] (n : ℕ)
    (hlo : n+1 ≠ finrank ℝ E) (hhi : n+2 ≠ finrank ℝ E + finrank ℝ W) :
    ExactMod (exitSet E (∅ : Set (Metric.sphere (0:W) 1))) n := by
  let A := exitSet E (∅ : Set W)
  have hA : A ⊆ minus ((0:E),(0:W)) := by
    rintro x (hx|hx) he
    · exact hx (congrArg Prod.fst he)
    · exact hx.elim
  have htotal : ExactMod A n := contract_factor E W n ((exact_origin E n).mpr hlo)
  have htop : ExactMod (minus ((0:E),(0:W))) (n+1) := (exact_origin (E × W) _).mpr
    (by rwa [finrank_prod])
  have hp := (punctured_exit E (0:W) isClosed_singleton ∅ n).mp (exactMod_restrict hA htotal htop)
  let S := Metric.sphere (0:W) 1
  have hnorm (s : S) : ‖s.val‖ = 1 := by simp [S]
  let p : C(S,minus (0:W)) := ⟨fun s => ⟨s.val,fun he => by
    have h := hnorm s; rw [he,norm_zero] at h; exact zero_ne_one h⟩,continuous_subtype_val.subtype_mk _⟩
  let i : C(minus (0:W),S) := {
    toFun x := ⟨‖x.val‖⁻¹ • x.val,by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.property)]⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.norm.inv₀ fun x => norm_ne_zero_iff.mpr x.property).smul continuous_subtype_val }
  have hi : i.comp p = ContinuousMap.id _ := ContinuousMap.ext fun s => Subtype.ext (by
    change ‖s.val‖⁻¹ • s.val = s.val
    rw [hnorm,inv_one,one_smul])
  exact exit_retract E (A := ∅) (B := ∅) p i (fun _ h => h.elim) (fun _ h => h.elim)
    ((ContinuousMap.Homotopy.refl (ContinuousMap.id _)).cast rfl hi.symm) (fun _ _ h => h.elim)
    (by simpa only [preimage_empty] using hp)

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.RealCell
